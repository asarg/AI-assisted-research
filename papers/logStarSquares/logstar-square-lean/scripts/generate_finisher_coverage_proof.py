#!/usr/bin/env python3
"""Emit explicit, kernel-checked geometric case analysis for finisher coverage."""
from pathlib import Path

def node(condition, yes, no):
    return (condition,yes,no)

n='U + V'
tree=node('y = -1',
  node('x = -1','frameSWCorner',node('x = 0','frameSouthEnd',node(f'x = {n}','frameSECorner',node(f'x = {n} - 1','frameSESouthAdj','frameSouth')))),
  node('x = -1',node('y = 0','frameSWWestAdj',node(f'y = {n}','frameNWCorner',node(f'y = {n} - 1','frameWestEnd','frameWest'))),
  node(f'y = {n}',node('x = 0','frameNWNorthAdj',node(f'x = {n}','frameNECorner',node(f'x = {n} - 1','frameNENorthAdj','frameNorth'))),
  node(f'x = {n}',node('y = 0','frameEastEnd',node(f'y = {n} - 1','frameNEEastAdj','frameEast')),
  node(f'x = {n} - 1',node('y = 0','eEndpoint',node(f'y = {n} - 1','innerNE','eastBoundary')),
  node(f'y = {n} - 1',node('x = 0','nEndpoint','northBoundary'),
  node(f'{n} ≤ x + y','fill',
  node('U ≤ x',
    node('y = 0',node(f'x = {n} - 2','eTerminalLow','eBottom'),node(f'x + y = {n} - 1',node(f'x = {n} - 2','eTerminalTop','eNormalTop'),node(f'x + y = {n} - 2','eNormalLow','eColumn'))),
    node('x = 0',node(f'y = {n} - 2','nTerminalLeft','nLeft'),node(f'x + y = {n} - 1',node(f'y = {n} - 2','nTerminalRight','nNormalRight'),node(f'x + y = {n} - 2','nNormalLeft','nRow')))
  ))))))))

def proof(t, indent=2, depth=0):
    pad=' '*indent
    if isinstance(t,str):
        return [pad+f'change Occurs U V .{t} x y',pad+'simp only [Occurs]',pad+'omega']
    c,a,b=t
    h=f'h{depth}'
    return [pad+f'by_cases {h} : {c}',pad+f'· rw [ite_eq_left {h}]']+proof(a,indent+2,depth+1)+[pad+f'· rw [ite_eq_right {h}]']+proof(b,indent+2,depth+1)

path=Path(__file__).resolve().parents[1]/'LogstarSquare/FinisherTiling.lean'
text=path.read_text()
start=text.index('  dsimp only\n',text.index('theorem kindAt_occurs'))+len('  dsimp only\n')
end=text.index('\ntheorem occurs_iff_kindAt',start)
text=text[:start]+'\n'.join(proof(tree))+'\n'+text[end:]
path.write_text(text)
