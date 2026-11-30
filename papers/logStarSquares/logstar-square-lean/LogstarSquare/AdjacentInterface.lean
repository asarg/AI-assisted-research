import LogstarSquare.LocalCut

/-!
# The concrete adjacent-level OUT/CHILD interface

This module counts the physical contacts selected by the exact relation
`child g ↔ output (g + 219)`, for `1 ≤ g ≤ 20`. Every cell and every
lattice direction is inspected, including faces that might be buried in
an assembly. The result is deliberately about this relation; relating it
to the complete cut of a compiled multilevel system is a separate task.

The generic proof works for every integer translation, without a
nonoverlap hypothesis. A distinct-position lower assembly offers at most
one matching cell to a fixed upper face. Upper assemblies with two reader
faces are allowed only with labels 12 and 13, and the lower assembly may
not contain both corresponding output labels 231 and 232.
-/

namespace LogstarSquare.AdjacentInterface

structure Face where
  cell : Cell
  dir : Dir
  label : Nat
  deriving DecidableEq, Repr, Inhabited

/-- All four faces of every cell, with actual system labels. -/
def faces (S : System) (A : Assembly) : List Face :=
  A.flatMap fun c =>
    directions.map fun d => ⟨c, d, S.edge c.tile d⟩

def childB (g : Nat) : Bool := decide (1 ≤ g ∧ g ≤ 20)

def childFaces (S : System) (A : Assembly) : List Face :=
  (faces S A).filter fun f => childB f.label

def hasLabelB (S : System) (A : Assembly) (g : Nat) : Bool :=
  (faces S A).any fun f => decide (f.label = g)

/-- The lower cell faces the translated upper face and has its exact
paired output label. This is a geometric and label check, not an intended
attachment annotation. -/
def matchesB (S : System) (v : Pos) (f : Face) (a : Cell) : Bool :=
  decide (a.pos = (f.cell.pos.add v).add f.dir.step ∧
    S.edge a.tile f.dir.opposite = f.label + 219)

def faceCount (S : System) (A : Assembly) (v : Pos) (f : Face) : Nat :=
  (A.filter (matchesB S v f)).length

/-- Number of facing pairs in the exact twenty-label adjacent interface.
`A` is the lower-level component; `B` is the upper-level component shifted
by `v`. Strengths and temperature do not enter this count. -/
def contactCount (S : System) (A B : Assembly) (v : Pos) : Nat :=
  ((childFaces S B).map (faceCount S A v)).sum

/-- A direct unit contribution from one lower cell, one upper cell, and
one upper direction. The translation is applied to the upper cell. -/
def indicator (S : System) (a b : Cell) (d : Dir) (v : Pos) : Nat :=
  if childB (S.edge b.tile d) then
    if matchesB S v ⟨b, d, S.edge b.tile d⟩ a then 1 else 0
  else 0

/-- The literal triple scan, included to expose the exact physical
contact relation independently of the filtered-face implementation. -/
def fullScan (S : System) (A B : Assembly) (v : Pos) : Nat :=
  (B.map fun b => (directions.map fun d =>
    (A.map fun a => indicator S a b d v).sum).sum).sum

private theorem sum_filter (p : α → Bool) (f : α → Nat) (xs : List α) :
    ((xs.filter p).map f).sum =
      (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hp : p x <;> simp [hp, ih]

private theorem length_filter (p : α → Bool) (xs : List α) :
    (xs.filter p).length =
      (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hp : p x <;> simp [hp, ih, Nat.add_comm]

private theorem sum_flatMap (f : α → List β) (g : β → Nat) (xs : List α) :
    ((xs.flatMap f).map g).sum =
      (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_zero (xs : List α) : (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Equality with the scan over every ordered cell pair and all four
directions. No boundary enumeration or candidate-translation premise is
hidden in the count. -/
theorem contactCount_eq_fullScan (S : System) (A B : Assembly) (v : Pos) :
    contactCount S A B v = fullScan S A B v := by
  unfold contactCount childFaces
  rw [sum_filter]
  unfold faces
  rw [sum_flatMap]
  unfold fullScan
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  cases hg : childB (S.edge b.tile d) <;>
    simp [Function.comp_apply, indicator, hg, faceCount, length_filter, sum_zero]

def UpperSafe (S : System) (A : Assembly) : Prop :=
  (childFaces S A).length ≤ 1 ∨
    (childFaces S A).map Face.label = [12, 13]

def LowerSafe (S : System) (A : Assembly) : Prop :=
  ¬ (hasLabelB S A 231 = true ∧ hasLabelB S A 232 = true)

def Safe (S : System) (A : Assembly) : Prop :=
  UpperSafe S A ∧ LowerSafe S A

theorem face_mem (S : System) {A : Assembly} {a : Cell}
    (ha : a ∈ A) (d : Dir) :
    (⟨a, d, S.edge a.tile d⟩ : Face) ∈ faces S A := by
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, ?_⟩
  exact List.mem_map.mpr ⟨d, Dir.mem_directions d, rfl⟩

theorem hasLabelB_of_edge {S : System} {A : Assembly} {a : Cell}
    {d : Dir} {g : Nat} (ha : a ∈ A) (hg : S.edge a.tile d = g) :
    hasLabelB S A g = true := by
  apply List.any_eq_true.mpr
  refine ⟨⟨a, d, S.edge a.tile d⟩, face_mem S ha d, ?_⟩
  exact decide_eq_true hg

private theorem filter_length_le_one
    {A : Assembly} {p : Cell → Bool} {q : Pos}
    (hA : A.Pairwise fun a b => a.pos ≠ b.pos)
    (hp : ∀ a, a ∈ A → p a = true → a.pos = q) :
    (A.filter p).length ≤ 1 := by
  induction A with
  | nil => simp
  | cons a A ih =>
      obtain ⟨ha, hA⟩ := List.pairwise_cons.mp hA
      by_cases hpa : p a = true
      · have ht : A.filter p = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb hpb
          exact ha b hb ((hp a (by simp) hpa).trans
            (hp b (by simp [hb]) hpb).symm)
        simp [hpa, ht]
      · have hi := ih hA (fun b hb hpb => hp b (by simp [hb]) hpb)
        simpa [List.filter_cons, hpa] using hi

/-- The all-translations geometric step. No upper/lower disjointness is
needed: a single lattice coordinate cannot host two cells of `A`. -/
theorem faceCount_le_one {S : System} {A : Assembly}
    (hA : A.Pairwise fun a b => a.pos ≠ b.pos) (v : Pos) (f : Face) :
    faceCount S A v f ≤ 1 := by
  apply filter_length_le_one hA
  intro a _ ha
  exact (of_decide_eq_true ha).1

theorem faceCount_zero {S : System} {A : Assembly} {v : Pos} {f : Face}
    (h : hasLabelB S A (f.label + 219) ≠ true) :
    faceCount S A v f = 0 := by
  have he : A.filter (matchesB S v f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha hm
    exact h (hasLabelB_of_edge ha (of_decide_eq_true hm).2)
  simp only [faceCount, he, List.length_nil]

private theorem sum_le_one_of_length_le_one {α : Type} (f : α → Nat)
    (xs : List α) (hx : xs.length ≤ 1)
    (hf : ∀ x, x ∈ xs → f x ≤ 1) : (xs.map f).sum ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
      cases xs with
      | nil => simpa using hf x (by simp)
      | cons y ys => simp only [List.length_cons] at hx; omega

private theorem pair_of_map_eq {xs : List Face}
    (h : xs.map Face.label = [12, 13]) :
    ∃ f g, xs = [f, g] ∧ f.label = 12 ∧ g.label = 13 := by
  cases xs with
  | nil => simp at h
  | cons f xs =>
      cases xs with
      | nil => simp at h
      | cons g xs =>
          have hh := List.cons.inj h
          have ht := List.cons.inj hh.2
          have he : xs = [] := List.map_eq_nil_iff.mp ht.2
          exact ⟨f, g, by simp [he], hh.1, ht.1⟩

/-- Structural interface safety implies at most one matching physical
face pair, uniformly over all integer translations. -/
theorem contactCount_le_one {S : System} {A B : Assembly}
    (hA : A.Pairwise fun a b => a.pos ≠ b.pos)
    (hlower : LowerSafe S A) (hupper : UpperSafe S B) (v : Pos) :
    contactCount S A B v ≤ 1 := by
  rcases hupper with hshort | hpair
  · exact sum_le_one_of_length_le_one (faceCount S A v)
      (childFaces S B) hshort (fun f _ => faceCount_le_one hA v f)
  · obtain ⟨f, g, hfg, hf, hg⟩ := pair_of_map_eq hpair
    have hcf := faceCount_le_one (S := S) hA v f
    have hcg := faceCount_le_one (S := S) hA v g
    by_cases h0 : hasLabelB S A 231 = true
    · have h1 : hasLabelB S A 232 ≠ true := fun h1 => hlower ⟨h0, h1⟩
      have hz : faceCount S A v g = 0 :=
        faceCount_zero (by simpa only [hg] using h1)
      simpa only [contactCount, hfg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hz, Nat.add_zero] using hcf
    · have hz : faceCount S A v f = 0 :=
        faceCount_zero (by simpa only [hf] using h0)
      simpa only [contactCount, hfg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hz, Nat.add_zero, Nat.zero_add] using hcg

/-! ## Checked local views for finite certificates -/

def viewFaces (V : AssemblyView) : List Face :=
  V.flatMap fun c =>
    directions.map fun d => ⟨c.cell, d, c.view.labels.edge d⟩

def viewSafeB (V : AssemblyView) : Bool :=
  let fs := viewFaces V
  let cs := fs.filter fun f => childB f.label
  decide (cs.length ≤ 1 ∨ cs.map Face.label = [12, 13]) &&
    !(fs.any (fun f => decide (f.label = 231)) &&
      fs.any (fun f => decide (f.label = 232)))

theorem viewFaces_eq {S : System} {V : AssemblyView}
    (hV : AssemblyViewValid S V) : viewFaces V = faces S (eraseView V) := by
  induction V with
  | nil => rfl
  | cons c V ih =>
      have hc := hV c (by simp)
      have ht : AssemblyViewValid S V := fun a ha => hV a (by simp [ha])
      unfold viewFaces faces eraseView at *
      simp only [List.flatMap_cons, List.map_cons]
      rw [ih ht]
      congr 1
      apply List.map_congr_left
      intro d _
      rw [hc.labels d]

/-- The finite checker inspects the complete validated labels. Its
Boolean output is converted into the actual system predicate. -/
theorem safe_of_view {S : System} {V : AssemblyView}
    (hV : AssemblyViewValid S V) (h : viewSafeB V = true) :
    Safe S (eraseView V) := by
  unfold viewSafeB at h
  rw [viewFaces_eq hV] at h
  obtain ⟨hu, hl⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_, ?_⟩
  · unfold UpperSafe childFaces
    exact of_decide_eq_true hu
  · intro hh
    have htrue : ((faces S (eraseView V)).any (fun f => decide (f.label = 231)) &&
        (faces S (eraseView V)).any (fun f => decide (f.label = 232))) = true :=
      Bool.and_eq_true_iff.mpr hh
    simp only [htrue, Bool.not_true, Bool.false_eq_true] at hl

end LogstarSquare.AdjacentInterface
