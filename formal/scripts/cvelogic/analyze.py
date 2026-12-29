#!/usr/bin/env python3
import argparse
from collections import Counter
import json
import re
import sys
import zipfile

CWE_RE = re.compile(r"\bCWE-(\d+)\b")

REGIME_A = {
    "CWE-119", "CWE-120", "CWE-121", "CWE-122", "CWE-123", "CWE-124",
    "CWE-125", "CWE-126", "CWE-127", "CWE-129", "CWE-134", "CWE-170",
    "CWE-194", "CWE-196", "CWE-242", "CWE-248", "CWE-252", "CWE-362",
    "CWE-364", "CWE-366", "CWE-369", "CWE-401", "CWE-415", "CWE-416",
    "CWE-457", "CWE-460", "CWE-467", "CWE-469", "CWE-476", "CWE-562",
    "CWE-590", "CWE-666", "CWE-667", "CWE-674", "CWE-676", "CWE-680",
    "CWE-704", "CWE-754", "CWE-755", "CWE-758", "CWE-761", "CWE-762",
    "CWE-763", "CWE-786", "CWE-787", "CWE-788", "CWE-806", "CWE-822",
    "CWE-823", "CWE-824", "CWE-825", "CWE-835", "CWE-843", "CWE-908",
    "CWE-909",
}

REGIME_B = {
    "CWE-190", "CWE-191", "CWE-192", "CWE-193", "CWE-195", "CWE-197",
    "CWE-681", "CWE-130", "CWE-131", "CWE-805",
}

LANES = {
    "lane1": {
        "name": "auth_state",
        "bridge": "Invariants, Core.Once",
        "cwes": {
            "CWE-287", "CWE-288", "CWE-290", "CWE-306", "CWE-862",
            "CWE-863", "CWE-269", "CWE-285", "CWE-372", "CWE-672",
        },
        "priority_cwes": ["CWE-287", "CWE-863", "CWE-288", "CWE-306", "CWE-862", "CWE-269", "CWE-290", "CWE-285", "CWE-372", "CWE-672"],
    },
    "lane2": {
        "name": "framing_bounds",
        "bridge": "Boundary.Counts, Core.Slots",
        "cwes": {"CWE-130", "CWE-444", "CWE-193", "CWE-436", "CWE-115"},
        "priority_cwes": ["CWE-130", "CWE-444", "CWE-193", "CWE-436", "CWE-115"],
    },
    "lane3": {
        "name": "calc_quota",
        "bridge": "StaveCore",
        "cwes": {"CWE-682", "CWE-697", "CWE-840", "CWE-837", "CWE-770"},
        "priority_cwes": ["CWE-682", "CWE-697", "CWE-840", "CWE-770", "CWE-837"],
    },
    "lane4": {
        "name": "canon_filter",
        "bridge": "Boundary.Guard, Buffers",
        "cwes": {"CWE-22", "CWE-178", "CWE-180", "CWE-185", "CWE-707", "CWE-20"},
        "priority_cwes": ["CWE-22", "CWE-180", "CWE-178", "CWE-185", "CWE-707", "CWE-20"],
    },
    "lane5": {
        "name": "ds_invariant",
        "bridge": "Core.Hash, Core.Node, Core.Handles",
        "cwes": {"CWE-664", "CWE-404", "CWE-665", "CWE-662", "CWE-212"},
        "priority_cwes": ["CWE-664", "CWE-665", "CWE-662", "CWE-404", "CWE-212"],
    },
    "lane6": {
        "name": "crypto_replay_toctou",
        "bridge": "Invariants.Reload, Boundary.Poison, Threads",
        "cwes": {"CWE-347", "CWE-294", "CWE-367", "CWE-327", "CWE-330", "CWE-345"},
        "priority_cwes": ["CWE-347", "CWE-294", "CWE-367", "CWE-345", "CWE-327", "CWE-330"],
    },
}

SYSTEMS_KW = re.compile(
    r"\b(linux|kernel|openssl|openssh|nginx|apache|httpd|envoy|haproxy|curl|libcurl|"
    r"sqlite|postgres|postgresql|mysql|redis|memcached|dnsmasq|bind|unbound|wireguard|"
    r"strongswan|iptables|nftables|sudo|polkit|systemd|glibc|musl|zlib|libpng|ffmpeg|"
    r"qemu|xen|kvm|docker|containerd|kubernetes|grpc|http/2|http2|tls|ssl|ssh|ipsec|"
    r"ike|bgp|dns|snmp|ldap|kerberos|oauth|jwt|saml|x\.509|asn\.1|tcp|udp|quic|sctp|"
    r"ntp|dhcp|ftp|smtp|imap|nfs|smb|cifs|ext4|btrfs|fuse|git|tar|unzip|zip|rsync|"
    r"wpa_supplicant|hostapd|bluez|cups|dbus|wayland|xorg|chromium|firefox|rust|golang|go)\b",
    re.IGNORECASE,
)

SCALAR_HINT_KW = re.compile(
    r"\b(length|size|offset|count|limit|quota|bound|header|frame|packet|chunk|block|"
    r"flag|bit|mask|state|step|stage|transition|epoch|nonce|sequence|seq|window|replay|"
    r"signature|digest|mac|tag|checksum|crc|version|role|permission|privilege|bypass|"
    r"negative|overflow|underflow|truncat|wrap|off-by-one|sign|unsigned|signed|"
    r"comparison|compare|calculation|round|fee|balance|rate|ttl|expire|expir|stale|"
    r"prefix|suffix|path|traversal|canonical|normalize|slash|dot|allowlist|blocklist|"
    r"filter|index|slot|bucket|hash|cache|node|tree|handle|refcount|counter|table)\b",
    re.IGNORECASE,
)

EXCLUDED_KW = re.compile(
    r"\b(wordpress plugin|joomla|drupal|magento|cross-site scripting|xss|sql injection|"
    r"csrf|wordpress theme|elementor|woocommerce)\b",
    re.IGNORECASE,
)


def extract_cwes(record: dict) -> list[str]:
    found = []
    seen = set()
    containers = record.get("containers") or {}
    sources = []
    cna = containers.get("cna")
    if isinstance(cna, dict):
        sources.append(cna)
    adp = containers.get("adp")
    if isinstance(adp, list):
        sources.extend(x for x in adp if isinstance(x, dict))
    for src in sources:
        for pt in src.get("problemTypes") or []:
            if not isinstance(pt, dict):
                continue
            for d in pt.get("descriptions") or []:
                if not isinstance(d, dict):
                    continue
                cid = d.get("cweId")
                if isinstance(cid, str):
                    for m in CWE_RE.findall(cid):
                        cwe = f"CWE-{m}"
                        if cwe not in seen:
                            seen.add(cwe)
                            found.append(cwe)
                desc = d.get("description")
                if isinstance(desc, str):
                    for m in CWE_RE.findall(desc):
                        cwe = f"CWE-{m}"
                        if cwe not in seen:
                            seen.add(cwe)
                            found.append(cwe)
    return found


def extract_desc(record: dict) -> str:
    cna = (record.get("containers") or {}).get("cna") or {}
    for d in cna.get("descriptions") or []:
        if isinstance(d, dict) and str(d.get("lang", "")).lower().startswith("en"):
            val = d.get("value")
            if isinstance(val, str) and val.strip():
                return " ".join(val.strip().split())
    for d in cna.get("descriptions") or []:
        if isinstance(d, dict) and isinstance(d.get("value"), str) and d["value"].strip():
            return " ".join(d["value"].strip().split())
    return ""


def extract_vendor_product(record: dict) -> tuple[str, str]:
    cna = (record.get("containers") or {}).get("cna") or {}
    for aff in cna.get("affected") or []:
        if not isinstance(aff, dict):
            continue
        vendor = str(aff.get("vendor") or "").strip()
        product = str(aff.get("product") or "").strip()
        if product and product.lower() != "n/a":
            if vendor.lower() == "n/a":
                vendor = ""
            return vendor, product
    return "", ""


def classify_regime(cwes: list[str]) -> tuple[str, str | None]:
    lane_hit = None
    for lane_id, meta in LANES.items():
        if any(c in meta["cwes"] for c in cwes):
            lane_hit = lane_id
            break
    if lane_hit is not None:
        if any(c in {"CWE-130", "CWE-193"} for c in cwes) and lane_hit == "lane2":
            return "hybrid_arith_boundary", lane_hit
        return "pure_logical_spec_required", lane_hit
    if any(c in REGIME_B for c in cwes):
        return "hybrid_arith_boundary", None
    if any(c in REGIME_A for c in cwes):
        return "asm_or_lang_trap", None
    return "other_cwe", None


def candidate_score(cwe: str, is_kev: bool, year: int, vendor: str, product: str, desc: str) -> int:
    if len(desc) < 60 or len(desc) > 900:
        return -1000
    if EXCLUDED_KW.search(desc) or EXCLUDED_KW.search(product):
        return -1000
    score = 0
    if is_kev:
        score += 45
    if 2018 <= year <= 2026:
        score += 12
    elif year >= 2014:
        score += 6
    text = f"{vendor} {product} {desc}"
    sys_hits = len(set(m.group(0).lower() for m in SYSTEMS_KW.finditer(text)))
    score += min(sys_hits * 10, 35)
    scalar_hits = len(set(m.group(0).lower() for m in SCALAR_HINT_KW.finditer(desc)))
    score += min(scalar_hits * 5, 30)
    if product:
        score += 5
    return score


def sanitize_sym(cve_id: str) -> str:
    return cve_id.lower().replace("-", "_")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cve-zip", required=True)
    ap.add_argument("--kev-json", required=True)
    ap.add_argument("--summary-out", required=True)
    ap.add_argument("--lanes-out", required=True)
    args = ap.parse_args()

    with open(args.kev_json, "r", encoding="utf-8") as f:
        kev_data = json.load(f)
    kev_ids = {
        v.get("cveID", "")
        for v in kev_data.get("vulnerabilities", [])
        if isinstance(v, dict) and v.get("cveID")
    }

    total_entries = 0
    published = 0
    rejected = 0
    with_cwe = 0
    kev_seen = 0
    kev_with_cwe = 0
    by_year = Counter()
    cwe_counts = Counter()
    regime_counts = Counter()
    kev_regime_counts = Counter()
    lane_counts = Counter()
    kev_lane_counts = Counter()

    lane_candidates: dict[str, list[tuple[int, dict]]] = {k: [] for k in LANES}

    with zipfile.ZipFile(args.cve_zip, "r") as zf:
        for info in zf.infolist():
            name = info.filename
            if not name.endswith(".json") or "/CVE-" not in name:
                continue
            total_entries += 1
            raw = zf.read(info)
            try:
                rec = json.loads(raw)
            except Exception:
                continue
            meta = rec.get("cveMetadata") or {}
            state = meta.get("state")
            if state != "PUBLISHED":
                if state == "REJECTED":
                    rejected += 1
                continue
            published += 1
            cve_id = str(meta.get("cveId") or "")
            pub_date = str(meta.get("datePublished") or "")
            year = 0
            if len(pub_date) >= 4 and pub_date[:4].isdigit():
                year = int(pub_date[:4])
                by_year[str(year)] += 1
            is_kev = cve_id in kev_ids
            if is_kev:
                kev_seen += 1
            cwes = extract_cwes(rec)
            if not cwes:
                regime_counts["no_cwe"] += 1
                if is_kev:
                    kev_regime_counts["no_cwe"] += 1
                continue
            with_cwe += 1
            if is_kev:
                kev_with_cwe += 1
            for c in cwes:
                cwe_counts[c] += 1
            regime, lane_hit = classify_regime(cwes)
            regime_counts[regime] += 1
            if is_kev:
                kev_regime_counts[regime] += 1

            desc = None
            vendor = ""
            product = ""
            for lane_id, lmeta in LANES.items():
                matched_cwes = [c for c in lmeta["priority_cwes"] if c in cwes]
                if not matched_cwes:
                    continue
                if lane_hit == lane_id:
                    lane_counts[lane_id] += 1
                    if is_kev:
                        kev_lane_counts[lane_id] += 1
                if desc is None:
                    desc = extract_desc(rec)
                    vendor, product = extract_vendor_product(rec)
                primary_cwe = matched_cwes[0]
                sc = candidate_score(primary_cwe, is_kev, year, vendor, product, desc)
                if sc < 25:
                    continue
                item = {
                    "cve_id": cve_id,
                    "sym": sanitize_sym(cve_id),
                    "cwe_id": primary_cwe,
                    "all_cwes": cwes[:5],
                    "kev": is_kev,
                    "published": pub_date[:10],
                    "year": year,
                    "vendor": vendor,
                    "product": product,
                    "description": desc[:450],
                    "score": sc,
                }
                bucket = lane_candidates[lane_id]
                if len(bucket) < 120:
                    bucket.append((sc, item))
                    bucket.sort(key=lambda x: (-x[0], x[1]["cve_id"]))
                elif sc > bucket[-1][0]:
                    bucket[-1] = (sc, item)
                    bucket.sort(key=lambda x: (-x[0], x[1]["cve_id"]))

    used_ids = set()
    selected_lanes = {}
    for lane_id, lmeta in LANES.items():
        picks = []
        used_cwes = Counter()
        for _, cand in lane_candidates[lane_id]:
            if cand["cve_id"] in used_ids:
                continue
            if used_cwes[cand["cwe_id"]] >= 2 and len(lane_candidates[lane_id]) > 20:
                continue
            picks.append(cand)
            used_ids.add(cand["cve_id"])
            used_cwes[cand["cwe_id"]] += 1
            if len(picks) == 4:
                break
        if len(picks) < 4:
            for _, cand in lane_candidates[lane_id]:
                if cand["cve_id"] in used_ids:
                    continue
                picks.append(cand)
                used_ids.add(cand["cve_id"])
                if len(picks) == 4:
                    break
        selected_lanes[lane_id] = {
            "name": lmeta["name"],
            "bridge": lmeta["bridge"],
            "cwes": sorted(lmeta["cwes"]),
            "cves": picks,
        }

    summary = {
        "kev_catalog_count": len(kev_ids),
        "total_zip_entries": total_entries,
        "published": published,
        "rejected": rejected,
        "with_cwe": with_cwe,
        "kev_matched_published": kev_seen,
        "kev_with_cwe": kev_with_cwe,
        "regime_counts": dict(regime_counts.most_common()),
        "regime_share_of_cwe": {
            k: round(v / with_cwe, 4) if with_cwe else 0.0
            for k, v in regime_counts.items()
            if k != "no_cwe"
        },
        "kev_regime_counts": dict(kev_regime_counts.most_common()),
        "kev_regime_share_of_cwe": {
            k: round(v / kev_with_cwe, 4) if kev_with_cwe else 0.0
            for k, v in kev_regime_counts.items()
            if k != "no_cwe"
        },
        "lane_counts": dict(lane_counts.most_common()),
        "kev_lane_counts": dict(kev_lane_counts.most_common()),
        "top_30_cwes": cwe_counts.most_common(30),
        "by_year": dict(sorted(by_year.items())),
        "selected_cve_count": sum(len(v["cves"]) for v in selected_lanes.values()),
    }

    with open(args.summary_out, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    with open(args.lanes_out, "w", encoding="utf-8") as f:
        json.dump(selected_lanes, f, indent=2)

    print(json.dumps({
        "published": published,
        "with_cwe": with_cwe,
        "kev_matched": kev_seen,
        "regimes": dict(regime_counts),
        "selected": summary["selected_cve_count"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
