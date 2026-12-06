
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import posixpath
import re
import shutil
import subprocess
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).resolve().parent
REPO = 'https://github.com/jtraverso/norin-sun-robust'
PDF_DOI = '10.5281/zenodo.24883965'
FIGURE = (HERE / 'marked-wedges.tex').read_text(encoding='utf-8').strip()
PREAMBLE = (HERE / 'preamble.tex').read_text(encoding='utf-8').strip()
TOKEN = re.compile(r'\$[^$\n]+\$|\x60[^\x60\n]+\x60|\[[^\]\n]+\]\([^)]+\)|\*\*[^*\n]+\*\*|\*[^*\n]+\*')
ESCAPES = str.maketrans({'#':r'\#','%':r'\%','&':r'\&','_':r'\_','§':r'\S{}'})
DOCS = ['01_manuscript/norin-sun','05_formalization/companion','06_proof_ledger/ledger','07_question8/question8']


def prose(line, folder):
    pieces, end = [], 0
    for match in TOKEN.finditer(line):
        pieces.append(line[end:match.start()].translate(ESCAPES))
        token=match[0]
        if token.startswith('$'):
            pieces.append(r'\(' + token[1:-1] + r'\)')
        elif token.startswith('\x60'):
            pieces.append(r'\nolinkurl{' + token[1:-1] + '}')
        elif token.startswith('['):
            name, dest = token[1:-1].split('](',1)
            if not dest.startswith('https://'):
                dest = REPO+'/blob/v1.0/'+quote(posixpath.normpath(folder+'/'+dest))
            pieces.append(r'\href{' + dest + '}{' + prose(name,folder) + '}')
        elif token.startswith('**'):
            pieces.append(r'\textbf{' + prose(token[2:-2],folder) + '}')
        else:
            pieces.append(r'\emph{' + prose(token[1:-1],folder) + '}')
        end=match.end()
    pieces.append(line[end:].translate(ESCAPES))
    return ''.join(pieces)


def tex_from_markdown(md):
    es = md.stem.endswith('-es')
    folder=md.parent.name
    first,*lines=md.read_text(encoding='utf-8-sig').splitlines()
    title=first[2:].replace('*','')
    affiliation='Investigador independiente, Santiago, Chile' if es else 'Independent researcher, Santiago, Chile'
    date='diciembre de 2026' if es else 'December 2026'
    babel='spanish,es-nodecimaldot' if es else 'american'
    tex=[PREAMBLE.replace('[american]',f'[{babel}]'),
         r'\hypersetup{pdflang='+('es-CL' if es else 'en-US')+r',colorlinks=true,urlcolor=blue,linkcolor=blue,pdftitle={'+title+r'},pdfauthor={Juan Pablo Traverso Gianini}}',
         r'\title{'+title+'}',
         r'\author{Juan Pablo Traverso Gianini\\\small '+affiliation+r'\\\small\href{mailto:jtraverso@gmail.com}{jtraverso@gmail.com}\quad\href{https://orcid.org/0009-0003-6068-4096}{ORCID 0009-0003-6068-4096}}',
         r'\date{Preprint 1.0 \enspace·\enspace '+date+'}',
         r'\begin{document}\raggedbottom\maketitle',
         r'\noindent DOI \url{https://doi.org/'+PDF_DOI+r'}\\',
         (r'Repositorio \url{' if es else r'Repository \url{')+REPO+'}',
         '']
    i=next(i for i,line in enumerate(lines) if line.startswith('## '))
    display=listing=references=False
    while i<len(lines):
        line=lines[i]; i+=1
        if line=='$$':
            tex.append(r'\]' if display else r'\[')
            display=not display
        elif line.startswith(('\x60\x60\x60','~~~')):
            tex.append(r'\end{verbatim}' if listing else r'\begin{verbatim}')
            listing=not listing
        elif display or listing:
            tex.append(line)
        elif line.startswith('### '):
            tex.append(r'\subsubsection{'+prose(line[4:],folder)+'}')
        elif line.startswith('## '):
            tex.append(r'\subsection{'+prose(line[3:],folder)+'}')
            if line[3:] in ('References','Referencias'):
                references=True
                tex.append(r'\begin{description}')
        elif line.startswith('!['):
            picture=FIGURE
            if es:
                picture=picture.replace('Open wedge','Cuña abierta').replace('Closed wedge','Cuña cerrada')
                picture=picture.replace('Two marked edges at a common vertex. The dashed pair is missing. The thin solid edge closes a triangle and produces a conflict.',
                  'Dos marcas con un vértice común. El par discontinuo indica una ausencia de adyacencia. La arista fina cierra un triángulo y produce un conflicto.')
            tex.append(picture)
        elif line.startswith('|'):
            heading=[s.strip() for s in line.strip('|').split('|')]
            cols=(r'@{}p{.23\linewidth}p{.42\linewidth}p{.27\linewidth}@{}' if folder=='05_formalization' else
                  r'@{}p{.26\linewidth}p{.69\linewidth}@{}' if folder=='06_proof_ledger' else
                  r'@{}p{.43\linewidth}p{.23\linewidth}p{.25\linewidth}@{}')
            row=' & '.join(r'\textbf{'+prose(p,folder)+'}' for p in heading)+r' \\'
            tex.extend([r'\begin{longtable}{'+cols+'}',r'\toprule',row,r'\midrule',r'\endfirsthead',r'\toprule',row,r'\midrule',r'\endhead',r'\bottomrule',r'\endfoot'])
            i+=1
            while i<len(lines) and lines[i].startswith('|'):
                cells=[s.strip() for s in lines[i].strip('|').split('|')]
                assert len(cells)==len(heading)
                tex.append(' & '.join(prose(cell,folder) for cell in cells)+r' \\')
                i+=1
            tex.append(r'\end{longtable}')
        elif references and (ref:=re.match(r'^(\d+)\.\s+(.*)',line)):
            tex.append(r'\item[{['+ref[1]+']}] '+prose(ref[2],folder))
        else:
            tex.append(prose(line,folder))
    if references: tex.append(r'\end{description}')
    assert not (display or listing)
    tex.append(r'\end{document}')
    return '\n'.join(tex)+'\n'


def build(tex, engine, output):
    dest=output/tex.parent.name
    dest.mkdir(parents=True,exist_ok=True)
    inp=dest/tex.name
    shutil.copyfile(tex,inp)
    pdf=dest/(tex.stem+'.pdf')
    env={**os.environ}
    env['PATH']=str(engine.parent)+os.pathsep+env.get('PATH','')
    for _ in range(2):
        run=subprocess.run([str(engine),'-interaction=nonstopmode','-halt-on-error',tex.name],
                           cwd=dest,env=env,capture_output=True)
        if run.returncode:
            raise RuntimeError(run.stdout.decode('utf-8','replace')[-4000:])
    log=pdf.with_suffix('.log').read_text(encoding='utf-8',errors='replace')
    assert 'Output written on '+pdf.name in log, pdf
    assert not re.search(r'Missing character:|Overfull \\[hv]box|undefined references|Fatal error',log), (
        pdf.name,[line for line in log.splitlines() if re.search(r'Missing character:|Overfull \\[hv]box|undefined references|Fatal error',line)])
    final=tex.with_suffix('.pdf')
    shutil.copyfile(pdf,final)
    return [tex.relative_to(ROOT).as_posix(), hashlib.sha256(tex.read_bytes()).hexdigest(),
            final.relative_to(ROOT).as_posix(),hashlib.sha256(final.read_bytes()).hexdigest()]


def main():
    parser=ArgumentParser()
    parser.add_argument('engine',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    texfiles=[]
    for base in DOCS:
        for lang in ('en','es'):
            md=ROOT/(base+'-'+lang+'.md')
            tex=md.with_suffix('.tex')
            tex.write_text(tex_from_markdown(md),encoding='utf-8')
            texfiles.append(tex)
    with ThreadPoolExecutor(2) as group:
        evidence=list(group.map(lambda tex:build(tex,args.engine.resolve(),args.output.resolve()),texfiles))
    (ROOT/'audit'/'PDF-BINDINGS.json').write_text(json.dumps(evidence,indent=2)+'\n',encoding='utf-8')

if __name__=='__main__':
    main()
