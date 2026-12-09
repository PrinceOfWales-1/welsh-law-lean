import json,sys,re
m=json.load(open('data/model.json',encoding='utf8'))
def show(inst,src,tgt=None,lang='en'):
    p=m[inst][lang]['provisions']
    pr=p[src]
    print('=====',inst,m[inst]['en']['meta']['title'],'|',src,'| heading:',pr['heading'][-1:] )
    for a in pr['ancestors'][-3:]:
        t=p[a]['text']
        if t: print('  ^',a,':',t[:300])
    print('  >',pr['text'][:500])
    if tgt:
        base=tgt
        while base and base not in p: base='/'.join(base.split('/')[:-1])
        if base:
            print('  target nearest existing:',base,p[base]['status'],'children:',[c.split('/')[-1]+('' if p[c]['status']=='inforce' else '['+p[c]['status']+']') for c in p[base]['children']][:30])
for line in sys.stdin:
    a=line.split()
    if a: show(*a)
