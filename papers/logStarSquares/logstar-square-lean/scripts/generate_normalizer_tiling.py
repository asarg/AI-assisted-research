from pathlib import Path
s='''import LogstarSquare.NormalizerPlacements

/-!
# Exact geometry of complete normalizer phases

Prepared columns occupy their actual variable-width footprints. Completing
one normalizer phase fills exactly its rectangle, including the west strip,
header and gutter. These lemmas assert occupancy, not production histories.
-/

namespace LogstarSquare.NormalizerGeometry

structure CompleteLayout (P : Layout) : Prop where
  width : 4 ≤ P.W
  height : 4 ≤ P.H
  hull_bounds : ∀ d y, 0 ≤ P.hull d y ∧ P.hull d y ≤ 2
  hull_bottom : ∀ d, P.hull d 0 = 0
  hull_top : ∀ d, P.hull d (P.H-1) = 2
  west_labels : ∀ d y, 1 ≤ y → y ≤ P.H-2 →
    P.west d y = 190 ∨ P.west d y = 18 ∨ P.west d y = 19 ∨
    P.west d y = 20 ∨ P.west d y = 10 ∨ P.west d y = 9

def sidePhase : Side → Phase | .f => .f | .r => .r

def baseX (P : Layout) : Side → Int | .f => 0 | .r => P.W+5

def PreparedPoint (P : Layout) (d : Side) (x y : Int) : Prop :=
  0 ≤ y ∧ y < P.H ∧ baseX P d ≤ x ∧ x ≤ baseX P d+P.W+P.hull d y

def ColumnPoint (P : Layout) (d : Side) (x y : Int) : Prop :=
  baseX P d-1 ≤ x ∧ x ≤ baseX P d+P.W+3 ∧ 0 ≤ y ∧ y ≤ P.H

def PreparedDomain (P : Layout) (d : Side) (A : Assembly) : Prop :=
  ∀ p, (∃ c ∈ A, c.pos=p) ↔ PreparedPoint P d p.x p.y

def ColumnDomain (P : Layout) (d : Side) (A : Assembly) : Prop :=
  ∀ p, (∃ c ∈ A, c.pos=p) ↔ ColumnPoint P d p.x p.y

theorem prepared_in_column {P : Layout} (hP : CompleteLayout P) (d : Side)
    {x y : Int} (h : PreparedPoint P d x y) : ColumnPoint P d x y := by
  have hh := hP.hull_bounds d y
  unfold PreparedPoint ColumnPoint at *
  omega

theorem phase_in_column {P : Layout} (hW : 4 ≤ P.W) (hH : 4 ≤ P.H) (d : Side) {k : Kind} {x y : Int}
    (h : Occurs P k x y) (hph : phase (containingPrimitive k)=sidePhase d) :
    ColumnPoint P d x y := by
  cases d <;> cases k <;>
    simp only [phase,containingPrimitive,sidePhase] at hph <;>
    simp only [Occurs] at h <;> simp only [ColumnPoint,baseX] <;>
    first | contradiction | omega

theorem joined_phase_point {P : Layout} (hW : 4 ≤ P.W) {k : Kind} {x y : Int}
    (h : Occurs P k x y) (hph : phase (containingPrimitive k)=.joined) :
    -1 ≤ x ∧ x ≤ 2*P.W+8 ∧ y=P.H+1 := by
  cases k <;> simp only [phase,containingPrimitive] at hph <;>
    simp only [Occurs] at h <;> first | contradiction | omega

theorem normalizer_outside_prepared {P : Layout} (hP : CompleteLayout P)
    (d : Side) (k : Kind) {x y : Int} (h : Occurs P k x y) :
    ¬PreparedPoint P d x y := by
  intro hp
  have hw := hP.width
  have hf := hP.hull_bounds .f y
  have hr := hP.hull_bounds .r y
  have hfb : y=0 → P.hull .f y=0 := fun he => he ▸ hP.hull_bottom .f
  have hrb : y=0 → P.hull .r y=0 := fun he => he ▸ hP.hull_bottom .r
  cases d <;> cases k <;>
    simp only [Occurs] at h <;> simp only [PreparedPoint,baseX] at hp <;> omega

'''
for side in ['f','r']:
    rx='x' if side=='f' else '(x-P.W-5)'
    s+=f'''theorem column_covered_{side} {{P : Layout}} (hP : CompleteLayout P) {{x y : Int}}
    (h : ColumnPoint P .{side} x y) :
    PreparedPoint P .{side} x y ∨
      ∃ k, Occurs P k x y ∧ phase (containingPrimitive k)=.{side} := by
  have hw := hP.width
  have hh := hP.height
  have hb := hP.hull_bounds .{side} y
  simp only [ColumnPoint,baseX] at h
  by_cases ht : y=P.H
  · right
'''
    tests=[(f'{rx}=-1','nw_u'),(f'{rx}=0','nw_r'),(f'{rx}<P.W','header_payload'),(f'{rx}=P.W','header_0'),(f'{rx}=P.W+1','header_1'),(f'{rx}=P.W+2','header_end_left')]
    indent='    '
    for i,(cond,k) in enumerate(tests):
        s+=indent+f'by_cases h{i} : {cond}\n'
        s+=indent+f'· exact ⟨.{side}_{k},by simp only [Occurs]; omega,rfl⟩\n'
        s+=indent+f'· '\
            + ('' if i+1<len(tests) else f'exact ⟨.{side}_header_end_right,by simp only [Occurs]; omega,rfl⟩\n')
        if i+1<len(tests):
            # The nested tactic starts immediately after bullet, so next line starts are managed later.
            s+='\n'
            indent+='  '
    # remove lonely bullet lines by joining next line into them
    import re
    s=re.sub(r'(?m)^(\s*)· \n\s*by_cases',r'\1· by_cases',s)
    s+=f'''  · by_cases hl : {rx}=-1
    · right
      by_cases h0 : y=0
      · exact ⟨.{side}_left_bottom,by simp only [Occurs]; omega,rfl⟩
      · by_cases h1 : y=P.H-1
        · exact ⟨.{side}_nw_l,by simp only [Occurs]; omega,rfl⟩
        · have he := hP.west_labels .{side} y (by omega) (by omega)
          rcases he with he | he | he | he | he | he
'''
    for i in range(6):
        s+=f'          · exact ⟨.{side}_left_{i},by simp only [Occurs]; omega,rfl⟩\n'
    s+=f'''    · by_cases hp : {rx}≤P.W+P.hull .{side} y
      · left
        simp only [PreparedPoint,baseX]
        omega
      · right
        by_cases h0 : y=0
        · have hz := hP.hull_bottom .{side}
          have hz' : P.hull .{side} y=0 := h0 ▸ hz
          by_cases h1 : {rx}=P.W+1
          · exact ⟨.{side}_fill_start_0_root,by simp only [Occurs]; omega,rfl⟩
          · by_cases h2 : {rx}=P.W+2
            · exact ⟨.{side}_fill_2_root,by simp only [Occurs]; omega,rfl⟩
            · exact ⟨.{side}_fill_3_root,by simp only [Occurs]; omega,rfl⟩
        · by_cases h1 : {rx}=P.W+1
          · exact ⟨.{side}_fill_start_0,by simp only [Occurs]; omega,rfl⟩
          · by_cases h2 : {rx}=P.W+2
            · by_cases he : P.hull .{side} y=1
              · exact ⟨.{side}_fill_start_1,by simp only [Occurs]; omega,rfl⟩
              · exact ⟨.{side}_fill_2,by simp only [Occurs]; omega,rfl⟩
            · by_cases he : P.hull .{side} y=2
              · exact ⟨.{side}_fill_start_2,by simp only [Occurs]; omega,rfl⟩
              · exact ⟨.{side}_fill_3,by simp only [Occurs]; omega,rfl⟩

'''
s+='''theorem column_covered {P : Layout} (hP : CompleteLayout P) (d : Side) {x y : Int}
    (h : ColumnPoint P d x y) :
    PreparedPoint P d x y ∨
      ∃ k, Occurs P k x y ∧ phase (containingPrimitive k)=sidePhase d := by
  cases d
  · exact column_covered_f hP h
  · exact column_covered_r hP h

theorem completed_column_domain {ids : Kind → Nat} {P : Layout} (hP : CompleteLayout P)
    (d : Side) {core : Assembly} (hc : PreparedDomain P d core) :
    ColumnDomain P d (phaseCells ids P (sidePhase d) ++ core) := by
  intro p
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases List.mem_append.mp ha with hn | hp
    · obtain ⟨k,_,hk,hph⟩ := (phaseCells_mem hP.width hP.height (sidePhase d) a).mp hn
      exact phase_in_column hP.width hP.height d hk hph
    · exact prepared_in_column hP d ((hc a.pos).mp ⟨a,hp,rfl⟩)
  · intro hp
    rcases column_covered hP d hp with hh | ⟨k,hk,hph⟩
    · obtain ⟨a,ha,he⟩ := (hc p).mpr hh
      exact ⟨a,List.mem_append_right _ ha,he⟩
    · exact ⟨⟨p,ids k⟩,List.mem_append_left _
        ((phaseCells_mem hP.width hP.height (sidePhase d) _).mpr ⟨k,rfl,hk,hph⟩),rfl⟩

end LogstarSquare.NormalizerGeometry
'''
Path('LogstarSquare/NormalizerTiling.lean').write_text(s)
