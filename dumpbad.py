import json
from collections import Counter
r=json.load(open('data/refs.json',encoding='utf8'))
m=json.load(open('data/model.json',encoding='utf8'))
bad=[x for x in r if x['res'] in ('missing','repealed')]
print(len(bad),Counter(x['how'] for x in bad))
with open('data/bad_refs.txt','w',encoding='utf8') as f:
  for n,x in enumerate(bad):
    t=m[x['from_inst']]['en']['provisions'][x['src']]['text']
    i=t.find(x['raw'][:12])
    f.write(f"#{n} {x['res']}\t{x['from_inst']}\t{x['src']}\t-> {x['target']}\t|| {t[max(0,i-150):i+200]}\n")
