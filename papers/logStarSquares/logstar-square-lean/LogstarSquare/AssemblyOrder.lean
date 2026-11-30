import LogstarSquare.Stability

/-!
# Typed containment, translation, and monotonicity of positive cuts

Containment is literal typed-cell containment. Compatibility requires equal
tile identities whenever positions coincide. The cut monotonicity proof uses
nonnegative physical strengths and distinct source cells; it does not assume
that an arbitrary subassembly is producible.
-/

namespace LogstarSquare.AssemblyOrder

theorem translateCell_comp (v w : Pos) (c : Cell) :
    translateCell v (translateCell w c) = translateCell (w.add v) c := by
  cases c
  simp only [translateCell, Pos.add]
  congr 2 <;> omega

theorem translate_comp (v w : Pos) (A : Assembly) :
    translate v (translate w A) = translate (w.add v) A := by
  simp only [translate, List.map_map, Function.comp_def, translateCell_comp]

theorem translate_append (v : Pos) (A B : Assembly) :
    translate v (A ++ B) = translate v A ++ translate v B := List.map_append

theorem translate_zero (A : Assembly) : translate Pos.zero A = A := by
  have he : translateCell Pos.zero = id := by
    funext c
    cases c
    simp [translateCell]
  simp [translate, he]

theorem translate_nonempty {A : Assembly} (hA : A ≠ []) (v : Pos) : translate v A ≠ [] := by
  intro he
  have hl := congrArg List.length he
  simp only [translate_length, List.length_nil] at hl
  exact hA (List.length_eq_zero_iff.mp hl)

theorem translate_mono {A B : Assembly} (h : A ⊆ B) (v : Pos) :
    translate v A ⊆ translate v B := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  exact List.mem_map.mpr ⟨a, h ha, rfl⟩

theorem distinctPositions_nodup {A : Assembly}
    (h : A.Pairwise (fun a b => a.pos ≠ b.pos)) : A.Nodup :=
  h.imp (fun hab he => hab (congrArg Cell.pos he))

theorem wellFormed_nodup {S : System} {A : Assembly} (h : wellFormedB S A = true) : A.Nodup :=
  distinctPositions_nodup ((wellFormedB_iff S A).mp h).2.2

theorem same_pos_eq {A : Assembly} (h : A.Pairwise (fun a b => a.pos ≠ b.pos))
    {a b : Cell} (ha : a ∈ A) (hb : b ∈ A) (hp : a.pos = b.pos) : a = b := by
  induction A with
  | nil => simp at ha
  | cons c A ih =>
      obtain ⟨hc, hd⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp ha with hac | hat
      · rcases List.mem_cons.mp hb with hbc | hbt
        · exact hac.trans hbc.symm
        · exact False.elim (hc b hbt (by simpa only [hac] using hp))
      · rcases List.mem_cons.mp hb with hbc | hbt
        · exact False.elim (hc a hat (by simpa only [hbc] using hp.symm))
        · exact ih hd hat hbt

def Compatible (A B : Assembly) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a.pos = b.pos → a = b

theorem Compatible.mono_right {A B C : Assembly} (h : Compatible A B) (hs : C ⊆ B) :
    Compatible A C := fun a ha b hb hp => h a ha b (hs hb) hp

theorem compatible_of_subset {S : System} {A B : Assembly}
    (hB : wellFormedB S B = true) (hs : A ⊆ B) : Compatible A B := by
  intro a ha b hb hp
  exact same_pos_eq ((wellFormedB_iff S B).mp hB).2.2 (hs ha) hb hp

theorem disjoint_of_no_shared {A B : Assembly} (hcompat : Compatible A B)
    (hno : ¬∃ b ∈ B, b ∈ A) : disjointB A B = true := by
  apply (disjointB_iff A B).mpr
  intro a ha b hb hp
  have he := hcompat a ha b hb hp
  exact hno ⟨b, hb, he ▸ ha⟩

theorem sum_le_of_nodup_subset {α : Type} {A B : List α}
    (hA : A.Nodup) (hsub : A ⊆ B) (f : α → Nat) :
    (A.map f).sum ≤ (B.map f).sum := by
  classical
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
      obtain ⟨hna, hA⟩ := List.nodup_cons.mp hA
      obtain ⟨left, right, hB, _⟩ := List.eq_append_cons_of_mem (a := a)
        (hsub (by simp))
      subst B
      have hs : A ⊆ left ++ right := by
        intro c hc
        have hm := hsub (List.mem_cons_of_mem a hc)
        rcases List.mem_append.mp hm with hl | hr
        · exact List.mem_append_left _ hl
        · rcases List.mem_cons.mp hr with he | hr
          · exact False.elim (hna (he ▸ hc))
          · exact List.mem_append_right _ hr
      have hi := ih hA hs
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hi ⊢
      omega

theorem cut_mono_left {S : System} {A B C : Assembly}
    (hA : A.Nodup) (hsub : A ⊆ B) : cut S A C ≤ cut S B C :=
  sum_le_of_nodup_subset hA hsub (fun a => (C.map (bond S a)).sum)

def mergeOrigin (A B : Assembly) (v w : Pos) : Pos :=
  (⟨-minX (A ++ translate v B), -minY (A ++ translate v B)⟩ : Pos).add w

/-- Exact positioned decomposition of an actual normalized merger. This
does not assert producibility of any deleted or projected cell set. -/
theorem placed_merge_perm (A B : Assembly) (v w : Pos) :
    (translate w (merged A B v)).Perm
      (translate (mergeOrigin A B v w) A ++
       translate (v.add (mergeOrigin A B v w)) B) := by
  have h := (normalize_perm_translate (A ++ translate v B)).map (translateCell w)
  change (translate w (merged A B v)).Perm
    (translate w (translate ⟨-minX (A ++ translate v B), -minY (A ++ translate v B)⟩
      (A ++ translate v B))) at h
  rw [translate_comp, translate_append, translate_comp] at h
  exact h

theorem placed_cut_eq (S : System) (A B : Assembly) (v o : Pos) :
    cut S (translate o A) (translate (v.add o) B) = cut S A (translate v B) := by
  rw [← translate_comp o v B, cut_translate]

end LogstarSquare.AssemblyOrder
