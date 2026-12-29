typedef unsigned int u32;
typedef unsigned long u64;
typedef unsigned char u8;
typedef unsigned short u16;
typedef int i32;
u32 ext_get(u32);

u32 plain(u32 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 0: r = b + 1; break;
    case 1: r = b * 5; break;
    case 2: r = b ^ 95; break;
    case 3: r = b >> 4; break;
    case 4: r = b - 109; break;
    case 5: r = (b & 116) + 6; break;
    case 6: r = b * b + 7; break;
    case 7: r = ~b + 8; break;
    case 8: r = b << 9; break;
    case 9: r = (b >> 10) ^ (b << 10); break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = b ^ 165; break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = b * b + 17; break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    default: return 0;
    }
    return r;
}

u32 holes(u32 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 5: r = b + 1; break;
    case 8: r = b >> 4; break;
    case 9: r = b - 109; break;
    case 10: r = (b & 116) + 6; break;
    case 11: r = b * b + 7; break;
    case 15: r = b + 11; break;
    case 16: r = b * 25; break;
    case 17: r = b ^ 165; break;
    case 18: r = b >> 1; break;
    case 19: r = b - 179; break;
    case 20: r = (b & 186) + 16; break;
    case 21: r = b * b + 17; break;
    case 22: r = ~b + 18; break;
    case 23: r = b << 6; break;
    case 24: r = (b >> 7) ^ (b << 7); break;
    case 27: r = b ^ 235; break;
    case 28: r = b >> 11; break;
    case 29: r = b - 249; break;
    case 30: r = (b & 256) + 26; break;
    case 31: r = b * b + 27; break;
    case 32: r = ~b + 28; break;
    case 33: r = b << 3; break;
    case 34: r = (b >> 4) ^ (b << 4); break;
    case 36: r = b * 65; break;
    case 37: r = b ^ 305; break;
    case 38: r = b >> 8; break;
    case 39: r = b - 319; break;
    case 40: r = (b & 326) + 36; break;
    case 41: r = b * b + 37; break;
    case 42: r = ~b + 38; break;
    case 43: r = b << 13; break;
    case 44: r = (b >> 1) ^ (b << 1); break;
    default: return 0;
    }
    return r + a;
}

u32 div_ok(u32 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 0: r = b + 1; break;
    case 1: r = b * 5; break;
    case 2: r = b ^ 95; break;
    case 3: r = b >> 4; break;
    case 4: r = b - 109; break;
    case 5: r = (b & 116) + 6; break;
    case 6: r = b * b + 7; break;
    case 7: r = b / (a - 6); break;
    case 8: r = b << 9; break;
    case 9: r = (b >> 10) ^ (b << 10); break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = b ^ 165; break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = b * b + 17; break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    default: return 0;
    }
    return r;
}

u32 div_bad(u32 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 0: r = b + 1; break;
    case 1: r = b * 5; break;
    case 2: r = b ^ 95; break;
    case 3: r = b >> 4; break;
    case 4: r = b - 109; break;
    case 5: r = (b & 116) + 6; break;
    case 6: r = b * b + 7; break;
    case 7: r = b / (a - 7); break;
    case 8: r = b << 9; break;
    case 9: r = (b >> 10) ^ (b << 10); break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = b ^ 165; break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = b * b + 17; break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    default: return 0;
    }
    return r;
}

u32 nodefault(u32 a, u32 b) {
    u32 r = 0;
    switch (a & 15) {
    case 0: r = b + 1; break;
    case 1: r = b * 5; break;
    case 2: r = b ^ 95; break;
    case 3: r = b >> 4; break;
    case 4: r = b - 109; break;
    case 5: r = (b & 116) + 6; break;
    case 6: r = b * b + 7; break;
    case 7: r = ~b + 8; break;
    case 8: r = b << 9; break;
    case 9: r = (b >> 10) ^ (b << 10); break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = b ^ 165; break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = b * b + 17; break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    }
    return r;
}

u32 wide(u64 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 3: r = b + 1; break;
    case 4: r = b * 5; break;
    case 5: r = b ^ 95; break;
    case 6: r = b >> 4; break;
    case 7: r = b - 109; break;
    case 8: r = (b & 116) + 6; break;
    case 9: r = b * b + 7; break;
    case 10: r = ~b + 8; break;
    case 11: r = b << 9; break;
    case 12: r = (b >> 10) ^ (b << 10); break;
    case 13: r = b + 11; break;
    case 14: r = b * 25; break;
    case 15: r = b ^ 165; break;
    case 16: r = b >> 1; break;
    case 17: r = b - 179; break;
    case 18: r = (b & 186) + 16; break;
    case 19: r = b * b + 17; break;
    case 20: r = ~b + 18; break;
    case 21: r = b << 6; break;
    case 22: r = (b >> 7) ^ (b << 7); break;
    case 23: r = b + 21; break;
    case 24: r = b * 45; break;
    case 25: r = b ^ 235; break;
    case 26: r = b >> 11; break;
    default: return 0;
    }
    return r;
}

u32 far(u32 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 0: r = b + 1; break;
    case 1: r = b * 5; break;
    case 2: r = b ^ 95; break;
    case 3: r = b >> 4; break;
    case 4: r = b - 109; break;
    case 5: r = (b & 116) + 6; break;
    case 6: r = b * b + 7; break;
    case 7: r = ~b + 8; break;
    case 8: r = b << 9; break;
    case 9: r = (b >> 10) ^ (b << 10); break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = b ^ 165; break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = b * b + 17; break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    case 20: r = b + 21; break;
    case 21: r = b * 45; break;
    case 22: r = b ^ 235; break;
    case 23: r = b >> 11; break;
    case 24: r = b - 249; break;
    case 25: r = (b & 256) + 26; break;
    case 26: r = b * b + 27; break;
    case 27: r = ~b + 28; break;
    case 28: r = b << 3; break;
    case 29: r = (b >> 4) ^ (b << 4); break;
    case 30: r = b + 31; break;
    case 31: r = b * 65; break;
    case 32: r = b ^ 305; break;
    case 33: r = b >> 8; break;
    case 34: r = b - 319; break;
    case 35: r = (b & 326) + 36; break;
    case 36: r = b * b + 37; break;
    case 37: r = ~b + 38; break;
    case 38: r = b << 13; break;
    case 39: r = (b >> 1) ^ (b << 1); break;
    case 40: r = b + 41; break;
    case 41: r = b * 85; break;
    case 42: r = b ^ 375; break;
    case 43: r = b >> 5; break;
    case 44: r = b - 389; break;
    case 45: r = (b & 396) + 46; break;
    case 46: r = b * b + 47; break;
    case 47: r = ~b + 48; break;
    case 48: r = b << 10; break;
    case 49: r = (b >> 11) ^ (b << 11); break;
    case 50: r = b + 51; break;
    case 51: r = b * 105; break;
    case 52: r = b ^ 445; break;
    case 53: r = b >> 2; break;
    case 54: r = b - 459; break;
    case 55: r = (b & 466) + 56; break;
    case 56: r = b * b + 57; break;
    case 57: r = ~b + 58; break;
    case 58: r = b << 7; break;
    case 59: r = (b >> 8) ^ (b << 8); break;
    case 60: r = b + 61; break;
    case 61: r = b * 125; break;
    case 62: r = b ^ 515; break;
    case 63: r = b >> 12; break;
    case 64: r = b - 529; break;
    case 65: r = (b & 536) + 66; break;
    case 66: r = b * b + 67; break;
    case 67: r = ~b + 68; break;
    case 68: r = b << 4; break;
    case 69: r = (b >> 5) ^ (b << 5); break;
    default: return 0;
    }
    return r;
}

u32 machine(u32 n, u32 s) {
    u32 r = 0, b = n, a = s;
    for (u32 i = 0; i < n; i++) {
    switch (a) {
    case 0: r = b + 1; break;
    case 1: r = b * 5; break;
    case 2: r = b ^ 95; break;
    case 3: a = i & 31; break;
    case 4: r = b - 109; break;
    case 5: r = (b & 116) + 6; break;
    case 6: r = b * b + 7; break;
    case 7: r = ~b + 8; break;
    case 8: r = b << 9; break;
    case 9: a = 4; break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = b ^ 165; break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = b * b + 17; break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    default: a = 3;
    }
    b = r + i;
    }
    return r;
}

u32 mem_ok(u32 p[8], u32 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 0: r = p[0] + 0; break;
    case 1: p[1] = b + 5; break;
    case 2: r = p[2] + 6; break;
    case 3: p[3] = b + 15; break;
    case 4: r = p[4] + 12; break;
    case 5: p[5] = b + 25; break;
    case 6: r = p[6] + 18; break;
    case 7: p[7] = b + 35; break;
    case 8: r = p[0] + 24; break;
    case 9: p[1] = b + 45; break;
    case 10: r = p[2] + 30; break;
    case 11: p[3] = b + 55; break;
    case 12: r = p[4] + 36; break;
    case 13: p[5] = b + 65; break;
    case 14: r = p[6] + 42; break;
    case 15: p[7] = b + 75; break;
    case 16: r = p[0] + 48; break;
    case 17: p[1] = b + 85; break;
    case 18: r = p[2] + 54; break;
    case 19: p[3] = b + 95; break;
    default: return 0;
    }
    return r;
}

u32 mem_bad(u32 p[8], u32 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 0: r = p[0] + 0; break;
    case 1: p[1] = b + 5; break;
    case 2: r = p[2] + 6; break;
    case 3: p[3] = b + 15; break;
    case 4: r = p[4] + 12; break;
    case 5: p[5] = b + 25; break;
    case 6: r = p[8] + 1; break;
    case 7: p[7] = b + 35; break;
    case 8: r = p[0] + 24; break;
    case 9: p[1] = b + 45; break;
    case 10: r = p[2] + 30; break;
    case 11: p[3] = b + 55; break;
    case 12: r = p[4] + 36; break;
    case 13: p[5] = b + 65; break;
    case 14: r = p[6] + 42; break;
    case 15: p[7] = b + 75; break;
    case 16: r = p[0] + 48; break;
    case 17: p[1] = b + 85; break;
    case 18: r = p[2] + 54; break;
    case 19: p[3] = b + 95; break;
    default: return 0;
    }
    return r;
}

u32 walk_ok(u32 *p, u32 n, u32 a) {
    u32 r = 0, b = 7;
    for (u32 i = 0; i < n; i++) {
    switch (a) {
    case 0: r += p[i]; break;
    case 1: p[i] = r; break;
    case 2: r ^= p[i] * 5; break;
    case 3: p[i] += 1; break;
    case 4: p[i] = b; break;
    case 5: r = p[i] >> 3; break;
    case 6: r = b * b + 7; break;
    case 7: r = ~b + 8; break;
    case 8: r = b << 9; break;
    case 9: r = (b >> 10) ^ (b << 10); break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = b ^ 165; break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = b * b + 17; break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    default: b++;
    }
    }
    return r;
}

u32 walk_bad(u32 *p, u32 n, u32 a) {
    u32 r = 0, b = 7;
    for (u32 i = 0; i <= n; i++) {
    switch (a) {
    case 0: r += p[i]; break;
    case 1: p[i] = r; break;
    case 2: r ^= p[i] * 5; break;
    case 3: p[i] += 1; break;
    case 4: p[i] = b; break;
    case 5: r = p[i] >> 3; break;
    case 6: r = b * b + 7; break;
    case 7: r = ~b + 8; break;
    case 8: r = b << 9; break;
    case 9: r = (b >> 10) ^ (b << 10); break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = b ^ 165; break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = b * b + 17; break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    default: b++;
    }
    }
    return r;
}

u32 bytes_ok(const u8 *p, u32 n) {
    u32 r = 0, b = 1;
    for (u32 i = 0; i < n; i++) {
    switch (p[i]) {
    case 97: b = r + 0; r = p[i] + 0; break;
    case 98: r = b * 5; break;
    case 99: r = b ^ 95; break;
    case 100: b = r + 3; r = p[i] + 3; break;
    case 101: r = b - 109; break;
    case 102: r = (b & 116) + 6; break;
    case 103: b = r + 6; r = p[i] + 6; break;
    case 104: r = ~b + 8; break;
    case 105: r = b << 9; break;
    case 106: b = r + 9; r = p[i] + 9; break;
    case 107: r = b + 11; break;
    case 108: r = b * 25; break;
    case 109: b = r + 12; r = p[i] + 12; break;
    case 110: r = b >> 1; break;
    case 111: r = b - 179; break;
    case 112: b = r + 15; r = p[i] + 15; break;
    case 113: r = b * b + 17; break;
    case 114: r = ~b + 18; break;
    case 115: b = r + 18; r = p[i] + 18; break;
    case 116: r = (b >> 7) ^ (b << 7); break;
    default: r++;
    }
    }
    return r;
}

u32 bytes_bad(const u8 *p, u32 n) {
    u32 r = 0, b = 1;
    for (u32 i = 0; i < n; i++) {
    switch (p[i]) {
    case 97: b = r + 0; r = p[i] + 0; break;
    case 98: r = b * 5; break;
    case 99: r = b ^ 95; break;
    case 100: r = p[i + 1]; break;
    case 101: r = b - 109; break;
    case 102: r = (b & 116) + 6; break;
    case 103: b = r + 6; r = p[i] + 6; break;
    case 104: r = ~b + 8; break;
    case 105: r = b << 9; break;
    case 106: b = r + 9; r = p[i] + 9; break;
    case 107: r = b + 11; break;
    case 108: r = b * 25; break;
    case 109: b = r + 12; r = p[i] + 12; break;
    case 110: r = b >> 1; break;
    case 111: r = b - 179; break;
    case 112: b = r + 15; r = p[i] + 15; break;
    case 113: r = b * b + 17; break;
    case 114: r = ~b + 18; break;
    case 115: b = r + 18; r = p[i] + 18; break;
    case 116: r = (b >> 7) ^ (b << 7); break;
    default: r++;
    }
    }
    return r;
}

u32 calls(u32 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 0: r = ext_get(b + 0); break;
    case 1: r = b * 5; break;
    case 2: r = b ^ 95; break;
    case 3: r = b >> 4; break;
    case 4: r = ext_get(b + 4); break;
    case 5: r = (b & 116) + 6; break;
    case 6: r = b * b + 7; break;
    case 7: r = ~b + 8; break;
    case 8: r = ext_get(b + 8); break;
    case 9: r = (b >> 10) ^ (b << 10); break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = ext_get(b + 12); break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = ext_get(b + 16); break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    default: return 0;
    }
    return r;
}

u32 local_ok(u32 a, u32 b) {
    u32 t[6] = {1, 2, 3, 4, 5, 6};
    u32 r = 0;
    switch (a) {
    case 0: t[0] = b + 0; break;
    case 1: t[1] = b + 1; break;
    case 2: t[2] = b + 2; break;
    case 3: t[3] = b + 3; break;
    case 4: t[4] = b + 4; break;
    case 5: t[5] = b + 5; break;
    case 6: t[0] = b + 6; break;
    case 7: t[1] = b + 7; break;
    case 8: t[2] = b + 8; break;
    case 9: t[3] = b + 9; break;
    case 10: t[4] = b + 10; break;
    case 11: t[5] = b + 11; break;
    case 12: t[0] = b + 12; break;
    case 13: t[1] = b + 13; break;
    case 14: t[2] = b + 14; break;
    case 15: t[3] = b + 15; break;
    case 16: t[4] = b + 16; break;
    case 17: t[5] = b + 17; break;
    case 18: t[0] = b + 18; break;
    case 19: t[1] = b + 19; break;
    default: return 0;
    }
    return r + t[b % 6];
}

u32 two(u32 a, u32 b) {
    u32 r = 0;
    switch (a) {
    case 0: r = b + 1; break;
    case 1: r = b * 5; break;
    case 2: r = b ^ 95; break;
    case 3: r = b >> 4; break;
    case 4: r = b - 109; break;
    case 5: r = (b & 116) + 6; break;
    case 6: r = b * b + 7; break;
    case 7: r = ~b + 8; break;
    case 8: r = b << 9; break;
    case 9: r = (b >> 10) ^ (b << 10); break;
    case 10: r = b + 11; break;
    case 11: r = b * 25; break;
    case 12: r = b ^ 165; break;
    case 13: r = b >> 1; break;
    case 14: r = b - 179; break;
    case 15: r = (b & 186) + 16; break;
    case 16: r = b * b + 17; break;
    case 17: r = ~b + 18; break;
    case 18: r = b << 6; break;
    case 19: r = (b >> 7) ^ (b << 7); break;
    default: return 0;
    }
    b = r;
    switch (b) {
    case 3: r = a * 9; break;
    case 4: r = b * 5; break;
    case 5: r = a * 11; break;
    case 6: r = b >> 4; break;
    case 7: r = a * 13; break;
    case 8: r = (b & 116) + 6; break;
    case 9: r = a * 15; break;
    case 10: r = ~b + 8; break;
    case 11: r = a * 17; break;
    case 12: r = (b >> 10) ^ (b << 10); break;
    case 13: r = a * 19; break;
    case 14: r = b * 25; break;
    case 15: r = a * 21; break;
    case 16: r = b >> 1; break;
    case 17: r = a * 23; break;
    case 18: r = (b & 186) + 16; break;
    case 19: r = a * 25; break;
    case 20: r = ~b + 18; break;
    case 21: r = a * 27; break;
    case 22: r = (b >> 7) ^ (b << 7); break;
    default: r = a;
    }
    return r;
}
