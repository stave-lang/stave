import json,sys
for p in sys.argv[2:]:
    print('==',p.split('/')[-1])
    n=0
    for l in open(p):
        try: d=json.loads(l)
        except Exception: continue
        if d.get('severity')!='error': continue
        n+=1
        if n>int(sys.argv[1]): continue
        t=d['data']
        a,b,c=t.rpartition('⊢')
        hyps=[x for x in a.split('\n') if ' : ' in x and not any(x.startswith(k) for k in ('T :','g :','rk :','top ','hT','hw'))]
        print(d['pos']['line'],'⊢',c.strip()[:300]); print('    '+'; '.join(h[:110] for h in hyps)[:900] if b else t[:300])
    print(n,'errors')
