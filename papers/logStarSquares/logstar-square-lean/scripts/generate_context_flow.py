#!/usr/bin/env python3
"""Check all actual producers of the four context-transition glues."""
from generate_private_atoms import source, save, chunk_every


def main():
    out = source(['LogstarSquare.Generated.FrozenContextFaces'])
    out += 'open RawContext\n\n'
    out += '''structure ContextPredecessor where
  context : Context
  upper : Bool
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

def ContextPredecessor.tile (p : ContextPredecessor) : Nat :=
  if p.upper then p.context.info.starter2 else p.context.info.h0

def contextPredecessors : Context → List ContextPredecessor
  | .mainF | .bridgeF => [⟨.mainF, false⟩]
  | .auxF | .finalF => [⟨.bridgeF, false⟩, ⟨.auxF, true⟩]
  | .mainR | .bridgeR => [⟨.mainR, false⟩]
  | .auxR | .finalR => [⟨.bridgeR, false⟩, ⟨.auxR, true⟩]

theorem context_predecessor_direction {c : Context} {p : ContextPredecessor}
    (hp : p ∈ contextPredecessors c) : p.context.direction = c.direction := by
  cases c <;> simp only [contextPredecessors, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl <;> rfl

theorem context_predecessor_upper {c : Context} {p : ContextPredecessor}
    (hp : p ∈ contextPredecessors c) (hu : p.upper = true) : p.context.auxiliary = true := by
  cases c <;> simp only [contextPredecessors, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl <;> cases hu <;> rfl

theorem context_seed_direction {c : Context} {r : SeedRole}
    (h : c.seed = some r) : c.direction = r := by
  cases c <;> cases r <;> simp_all [Context.seed, Context.direction]

def ContextFlowProducerSpec (t : Nat) : Prop := ∀ c : Context,
  freeSystem.edge t .north = c.info.incoming →
    ∃ p ∈ contextPredecessors c, t = p.tile

def contextFlowProducerViewB (t : Nat) (V : TileView) : Bool := contexts.all fun c =>
  decide (V.labels.edge .north = c.info.incoming →
    (contextPredecessors c).any (fun p => t == p.tile) = true)

theorem contextFlowProducerSpec_of_view {t : Nat} {V : TileView}
    (hV : TileViewValid freeSystem t V) (h : contextFlowProducerViewB t V = true) :
    ContextFlowProducerSpec t := by
  intro c he
  have hc := of_decide_eq_true (List.all_eq_true.mp h c c.mem_contexts)
  simp only [hV.labels] at hc
  obtain ⟨p, hp, ht⟩ := List.any_eq_true.mp (hc he)
  exact ⟨p, hp, by simpa only [beq_iff_eq] using ht⟩

theorem context_incoming_range (c : Context) : 20 < c.info.incoming ∧ c.info.incoming < 220 := by
  cases c <;> decide +kernel

'''
    save('FrozenContextFlowCommon', out)
    previous = 'FrozenContextFlowCommon'
    for chunk, start in enumerate(range(0, 1549, 128)):
        name = f'FrozenContextFlow{chunk:02d}'
        out = source(['LogstarSquare.Generated.' + previous])
        for t in range(start, min(start + 128, 1549)):
            out += f'theorem contextFlowProducerSpec{t:04d} : ContextFlowProducerSpec {t} :=\n'
            out += f'  contextFlowProducerSpec_of_view tv{t:04d}_valid (by decide +kernel)\n\n'
        save(name, out)
        previous = name
    out = source(['LogstarSquare.Generated.' + previous])
    out = chunk_every(out, 'contextFlowProducerIDs', 'ContextFlowProducerSpec', list(map(str, range(1549))),
                      [f'contextFlowProducerSpec{t:04d}' for t in range(1549)])
    out += '''theorem contextFlowProducerIDs_eq : contextFlowProducerIDs = List.range freeSystem.tiles.size := rfl

theorem frozen_context_flow_producers (t : Nat) (ht : t < freeSystem.tiles.size) : ContextFlowProducerSpec t := by
  have h : Every ContextFlowProducerSpec (List.range freeSystem.tiles.size) :=
    Eq.mp (congrArg (Every ContextFlowProducerSpec) contextFlowProducerIDs_eq) contextFlowProducerIDs_checked
  exact h.sound t (List.mem_range.mpr ht)
'''
    save('FrozenContextFlowProducers', out)


if __name__ == '__main__':
    main()
