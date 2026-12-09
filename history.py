"""Find the amendment notes (commentaries) legislation.gov.uk attaches to a provision."""
import re, sys, os
from lxml import etree
HERE = os.path.dirname(os.path.abspath(__file__))
NS = '{http://www.legislation.gov.uk/namespaces/legislation}'
_cache = {}
def load(inst, lang='en'):
    k = (inst, lang)
    if k not in _cache:
        t = etree.parse(os.path.join(HERE, 'data', 'raw', inst.replace('/', '_') + '_%s.xml' % lang))
        comm = {c.get('id'): re.sub(r'\s+', ' ', ''.join(c.itertext())).strip() for c in t.iter(NS + 'Commentary')}
        _cache[k] = (t, comm)
    return _cache[k]
def notes(inst, path, lang='en'):
    t, comm = load(inst, lang)
    uri = 'http://www.legislation.gov.uk/id/%s/%s' % (inst, path)
    out = []
    for el in t.iter():
        if el.get('IdURI') == uri:
            tgt = el.getparent() if el.getparent() is not None and el.getparent().tag == NS + 'P1group' else el
            for r in tgt.iter(NS + 'CommentaryRef'):
                c = comm.get(r.get('Ref'))
                if c and c not in out: out.append(c)
            break
    return out
if __name__ == '__main__':
    for line in sys.stdin:
        a = line.split()
        if not a: continue
        print('==', a[0], a[1])
        for n in notes(a[0], a[1])[:6]: print('   ', n[:260])
