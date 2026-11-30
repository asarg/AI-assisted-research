from pathlib import Path
s='''import LogstarSquare.NormalizerJoin

/-!
# Production of the detector and top arms after the physical column join

Every external post-join support is an actually occupied normalizer header
cell. Remaining supports are supplied by earlier whole post-join primitives.
-/

namespace LogstarSquare.NormalizerGeometry
open Compiler Ports GeometricSemantics

theorem joined_external_provider {P : Layout} (hW : 4 ≤ P.W) (hH : 4 ≤ P.H)
    (g : Primitive) (o : Pos) (hph : phase g=.joined) (hl : Located P g o)
    (p : Port) (hp : p∈[support1 g,support2 g])
    (hext : ∀ k, phase (containingPrimitive k)=.joined →
      ¬Occurs P k (p.pos.add o).x (p.pos.add o).y) :
    ∃ k, phase (containingPrimitive k)≠.joined ∧
      Occurs P k (p.pos.add o).x (p.pos.add o).y ∧ (tile k).edge p.dir=p.glue := by
  cases g <;> try cases hph
'''
def external(k,ind='      '):
    return ind+f'exact ⟨.{k},by decide,by simp only [Occurs]; omega,rfl⟩\n'
def internal(k,ind='      '):
    return ind+f'exact False.elim (hext .{k} rfl (by simp only [Occurs]; omega))\n'
for g in ['detector','post_left','post_left_end','post_right','post_right_end']:
    s+=f'''  case {g} =>
    simp only [Located,Occurs] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · simp only [support1,Pos.add,Int.add_zero,Int.zero_add] at hext ⊢
'''
    if g=='detector': s+=external('f_header_end_right')
    if g=='post_left':
        s+='      by_cases he : o.x=P.W+2\n      · '+internal('detector_f','').rstrip()+'\n      · '+internal('post_left','').rstrip()+'\n'
    if g=='post_left_end': s+=internal('post_left')
    if g=='post_right_end': s+=external('r_header_end_right')
    if g=='post_right':
        conds=[('o.x=P.W+5','r_nw_r'),('o.x<2*P.W+5','r_header_payload'),('o.x=2*P.W+5','r_header_0'),('o.x=2*P.W+6','r_header_1')]
        ind='      '
        for i,(cond,k) in enumerate(conds):
            s+=ind+f'by_cases h{i} : {cond}\n'+ind+'· '+external(k,'').rstrip()+'\n'+ind+'· '
            if i==len(conds)-1:s+=external('r_header_end_left','')
            else:s+='\n';ind+='  '
    s+='    · simp only [support2,Pos.add,Int.add_zero,Int.zero_add] at hext ⊢\n'
    if g=='detector': s+=external('r_nw_u')
    if g=='post_left_end': s+=external('f_nw_u')
    if g=='post_left':
        conds=[('o.x=0','f_nw_r'),('o.x<P.W','f_header_payload'),('o.x=P.W','f_header_0'),('o.x=P.W+1','f_header_1')]
        ind='      '
        for i,(cond,k) in enumerate(conds):
            s+=ind+f'by_cases h{i} : {cond}\n'+ind+'· '+external(k,'').rstrip()+'\n'+ind+'· '
            if i==len(conds)-1:s+=external('f_header_end_left','')
            else:s+='\n';ind+='  '
    if g=='post_right':
        s+='      by_cases he : o.x=P.W+5\n      · '+internal('detector_r','').rstrip()+'\n      · '+internal('post_right','').rstrip()+'\n'
    if g=='post_right_end':s+=internal('post_right')
import re
s=re.sub(r'(?m)^(\s*)· \n\s*by_cases',r'\1· by_cases',s)
s+='''
def ContainsPhase (ids : Kind → Nat) (P : Layout) (ph : Phase) (H : Assembly) : Prop :=
  ∀ c∈phaseCells ids P ph, c∈H

theorem joined_boundary_supplies {n s j : Nat} {P : Layout} {H : Assembly}
    (hj : j < levelCount n) (hW : 4 ≤ P.W) (hH : 4 ≤ P.H)
    (hf : ContainsPhase (fun k => tileId k+atomTileOffset n j) P .f H)
    (hr : ContainsPhase (fun k => tileId k+atomTileOffset n j) P .r H) :
    BoundarySupplies (fullCompilerSystem n s) (levelGlue (j+1)) P .joined H := by
  intro g o hph hl p hp hext
  obtain ⟨k,hkph,hk,hface⟩ := joined_external_provider hW hH g o hph hl p hp hext
  have hc : (⟨p.pos.add o,tileId k+atomTileOffset n j⟩ : Cell)∈H := by
    have hmem := (phaseCells_mem (ids := fun k => tileId k+atomTileOffset n j)
      hW hH (phase (containingPrimitive k)) ⟨p.pos.add o,tileId k+atomTileOffset n j⟩).mpr
      ⟨k,rfl,hk,rfl⟩
    cases he : phase (containingPrimitive k) with
    | f => exact hf _ (by simpa only [he] using hmem)
    | r => exact hr _ (by simpa only [he] using hmem)
    | joined => exact False.elim (hkph he)
  refine ⟨⟨p.pos.add o,tileId k+atomTileOffset n j⟩,hc,rfl,?_⟩
  change (fullCompilerSystem n s).edge (tileId k+atomTileOffset n j) p.dir=levelGlue (j+1) p.glue
  rw [fullCompilerSystem_atom_shift_edge hj (tileId_valid k),literal_tile,hface]

theorem joined_outside_columns {P : Layout} {F R : Assembly}
    (hW : 4 ≤ P.W) (hF : ColumnDomain P .f F) (hR : ColumnDomain P .r R) :
    OutsidePhase P .joined (F++R) := by
  intro a ha k hph hk
  have hh := joined_phase_point hW hk hph
  rcases List.mem_append.mp ha with hf | hr
  · have h := (hF a.pos).mp ⟨a,hf,rfl⟩
    simp only [ColumnPoint] at h
    omega
  · have h := (hR a.pos).mp ⟨a,hr,rfl⟩
    simp only [ColumnPoint] at h
    omega

theorem fullCompiler_postjoin_complete {n s j : Nat} {P : Layout} {F R : Assembly}
    (hj : j < levelCount n) (htau : 16*n ≤ 2*s) (hs : 0<s)
    (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) (hTop : ∀ d, P.hull d (P.H-1)=2)
    (hF : Realizable (fullCompilerSystem n s) F) (hR : Realizable (fullCompilerSystem n s) R)
    (hdF : ColumnDomain P .f F) (hdR : ColumnDomain P .r R)
    (hnF : ContainsPhase (fun k => tileId k+atomTileOffset n j) P .f F)
    (hnR : ContainsPhase (fun k => tileId k+atomTileOffset n j) P .r R) :
    Realizable (fullCompilerSystem n s)
      (phaseCells (fun k => tileId k+atomTileOffset n j) P .joined ++ (F++R)) := by
  apply fullCompiler_normalizer_phase hj htau hs hW hH hTop
    (fullCompiler_normalized_columns_join hj hs hW hH hF hR hdF hdR hnF hnR)
    (joined_outside_columns hW hdF hdR)
  apply joined_boundary_supplies hj hW hH
  · exact fun c hc => List.mem_append_left _ (hnF c hc)
  · exact fun c hc => List.mem_append_right _ (hnR c hc)

end LogstarSquare.NormalizerGeometry
'''
Path('LogstarSquare/NormalizerPostJoin.lean').write_text(s)
