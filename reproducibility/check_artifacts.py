
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from urllib.parse import unquote
import xml.etree.ElementTree as ET
import pymupdf

root=Path(__file__).resolve().parents[1]
doi='10.5281/zenodo.24883965'
repo='https://github.com/jtraverso/norin-sun-robust'
stem=('01_manuscript/norin-sun','05_formalization/companion','06_proof_ledger/ledger','07_question8/question8')
display=lambda s:re.findall(r'(?ms)^\$\$\n(.*?)^\$\$',s)
tex_display=lambda s:re.findall(r'(?ms)^\\\[\n(.*?)^\\\]$',s)
inline=lambda s:Counter(re.findall(r'(?<!\$)\$(?!\$)([^$\n]+)\$(?!\$)',s))
headers=lambda s:[len(x) for x in re.findall(r'^(#{2,3}) ',s,re.M)]
hash_file=lambda p: sha256(p.read_bytes()).hexdigest()

for base in stem:
    en,es=[(root/(base+'-'+lang+'.md')).read_text(encoding='utf-8') for lang in ('en','es')]
    assert display(en)==display(es)
    assert inline(en)==inline(es), base
    assert headers(en)==headers(es)
    for lang,md in [('en',en),('es',es)]:
        path=root/(base+'-'+lang)
        tex=path.with_suffix('.tex').read_text(encoding='utf-8')
        assert display(md)==tex_display(tex)
        for target in re.findall(r'\]\(([^)]+)\)',md):
            if not target.startswith('https://'): assert (path.parent/target).is_file(), (path,target)
        assert 'Preprint 1.0' in md and doi in md
        assert not re.search(r'[\x00-\x08\x0b\x0c\x0e-\x1f]',md+tex)
    print(f'PASS bilingual and TeX parity: {base}, {len(display(en))} displays.')

prefix=repo+'/blob/v1.0/'
data=json.loads((root/'audit/PDF-BINDINGS.json').read_text(encoding='utf-8'))
assert len(data)==8
for tex,th,pdf,ph in data:
    assert hash_file(root/tex)==th and hash_file(root/pdf)==ph
    with pymupdf.open(root/pdf) as doc:
        assert doc.metadata['format']=='PDF 1.7'
        assert doi in doc[0].get_text() and 'Preprint 1.0' in doc[0].get_text()
        uris=[link['uri'] for page in doc for link in page.get_links() if 'uri' in link]
        assert 'https://doi.org/'+doi in uris and repo in uris
        for uri in uris:
            if uri.startswith(prefix):
                assert (root/unquote(uri[len(prefix):])).is_file(), (pdf,uri)
        print(f'PASS render binding and hyperlinks: {pdf}, {len(doc)} pages.')
shape=lambda file:[(node.tag,sorted(node.attrib.items())) for node in ET.parse(root/'01_manuscript'/file).iter() if node.tag.endswith(('circle','path','rect'))]
assert shape('marked-wedges.svg')==shape('marked-wedges-es.svg')
print('PASS figure geometry.')
