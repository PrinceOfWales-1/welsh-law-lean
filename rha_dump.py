"""Dump the text of chosen Renting Homes (Wales) Act 2016 provisions, as a numbered outline."""
import json, sys, re
sys.stdout.reconfigure(encoding='utf-8')
m = json.load(open('data/model.json', encoding='utf-8'))
P = m['anaw/2016/1']['en']['provisions']
def clean(t): return re.sub(r'⟦AMD⟧', '[amends]', re.sub(r'⟦/?C[^⟧]*⟧', '', t or '')).strip()
def show(k, d=0, out=None):
    p = P[k]
    st = '' if p['status'] == 'inforce' else ' [%s]' % p['status']
    h = (p.get('heading') or [''])[-1] if d == 0 else ''
    out.append('  ' * d + '(%s)%s %s%s' % (p.get('num') or k, st, ('{' + h + '} ') if h else '', clean(p.get('text'))))
    for c in p.get('children', []):
        show(c, d + 1, out)
out = []
for k in sys.argv[1:]:
    show(k, 0, out); out.append('')
print('\n'.join(out))
