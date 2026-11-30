import LogstarSquare.ReaderViewCertificates
import LogstarSquare.PrivateDocking

/-!
# Finite typed atom support and private docking checks

Every cached cell has a checked physical tile view, reader mask, tile-to-atom
address, and canonical typed template. The checks quantify over all actual
cells and faces. No legal attachment or ownership premise is hidden inside
the finite predicates.
-/

namespace LogstarSquare.AtomViewCertificates
open Ports PrivateAtoms ReaderAttachment ReaderViewCertificates
open CooperativeOwnership PrivateDocking

deriving instance ReflBEq, LawfulBEq for Port

structure AtomCellView where
  base : ReaderCellView
  address : Option AtomAddress
  template : AtomTemplate

abbrev AtomAssemblyView := List AtomCellView

def cells (V : AtomAssemblyView) : Assembly := V.map (fun c => c.base.cell)
def readerView (V : AtomAssemblyView) : ReaderAssemblyView := V.map (·.base)

def AtomCellViewValid (S : System) (reader : ReaderMask)
    (atoms : Nat → AtomTemplate) (address : Nat → Option AtomAddress)
    (c : AtomCellView) : Prop :=
  ReaderCellViewValid S (maskRoles reader) c.base ∧
  c.base.cell.tile < S.tiles.size ∧
  address c.base.cell.tile = c.address ∧
  ∀ a, c.address = some a → atoms a.atom = c.template

def AtomAssemblyViewValid (S : System) (reader : ReaderMask)
    (atoms : Nat → AtomTemplate) (address : Nat → Option AtomAddress)
    (V : AtomAssemblyView) : Prop :=
  ∀ c ∈ V, AtomCellViewValid S reader atoms address c

theorem AtomCellViewValid.of_some {S : System} {reader : ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {c : ReaderCellView} {a : AtomAddress} {T : AtomTemplate}
    (hc : ReaderCellViewValid S (maskRoles reader) c)
    (hbound : c.cell.tile < S.tiles.size)
    (ha : address c.cell.tile = some a) (hT : atoms a.atom = T) :
    AtomCellViewValid S reader atoms address ⟨c, some a, T⟩ := by
  refine ⟨hc, hbound, ha, ?_⟩
  intro b hb
  cases Option.some.inj hb
  exact hT

theorem AtomCellViewValid.of_none {S : System} {reader : ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {c : ReaderCellView} {T : AtomTemplate}
    (hc : ReaderCellViewValid S (maskRoles reader) c)
    (hbound : c.cell.tile < S.tiles.size) (ha : address c.cell.tile = none) :
    AtomCellViewValid S reader atoms address ⟨c, none, T⟩ := by
  refine ⟨hc, hbound, ha, ?_⟩
  intro a ha
  cases ha

theorem AtomAssemblyViewValid.nil (S : System) (reader : ReaderMask)
    (atoms : Nat → AtomTemplate) (address : Nat → Option AtomAddress) :
    AtomAssemblyViewValid S reader atoms address [] := by
  intro c hc
  simp at hc

theorem AtomAssemblyViewValid.cons {S : System} {reader : ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {c : AtomCellView} {V : AtomAssemblyView}
    (hc : AtomCellViewValid S reader atoms address c)
    (hV : AtomAssemblyViewValid S reader atoms address V) :
    AtomAssemblyViewValid S reader atoms address (c :: V) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hc
  · exact hV a ha

theorem readerView_erase (V : AtomAssemblyView) :
    eraseReaderView (readerView V) = cells V := by
  simp only [eraseReaderView, readerView, cells, List.map_map, Function.comp_def]

theorem AtomAssemblyViewValid.readers {S : System} {reader : ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {V : AtomAssemblyView} (hV : AtomAssemblyViewValid S reader atoms address V) :
    ReaderAssemblyViewValid S (maskRoles reader) (readerView V) := by
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  exact (hV v hv).1

theorem view_external_eq {S : System} {reader : ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {V : AtomAssemblyView} (hV : AtomAssemblyViewValid S reader atoms address V) :
    viewExternalReaderPorts (readerView V) = externalReaderPorts S reader (cells V) := by
  rw [viewExternalReaderPorts_eq hV.readers, readerView_erase]

theorem view_supplies_iff {S : System} {reader : ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {V : AtomAssemblyView} (hV : AtomAssemblyViewValid S reader atoms address V) (p : Port) :
    viewSuppliesB (readerView V) p = true ↔ Supplies S (cells V) p := by
  rw [viewSuppliesB_iff hV.readers, readerView_erase]

def suppliedOrExternalViewB (V : AtomAssemblyView) (p : Port) : Bool :=
  viewSuppliesB (readerView V) p || decide (p ∈ viewExternalReaderPorts (readerView V))

theorem suppliedOrExternal_of_view {S : System} {reader : ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {V : AtomAssemblyView} (hV : AtomAssemblyViewValid S reader atoms address V)
    {p : Port} (h : suppliedOrExternalViewB V p = true) :
    SuppliedOrExternal S (cells V) (externalReaderPorts S reader (cells V)) p := by
  simp only [suppliedOrExternalViewB, Bool.or_eq_true] at h
  rcases h with hs | he
  · exact Or.inl ((view_supplies_iff hV p).mp hs)
  · right
    simpa only [view_external_eq hV] using of_decide_eq_true he

def atomSupportsViewB (V : AtomAssemblyView) (c : AtomCellView) : Bool :=
  match c.address with
  | none => true
  | some a =>
    c.template.hull.all (fun h => decide (translateCell (c.base.cell.pos.sub a.offset) h ∈ cells V)) &&
    suppliedOrExternalViewB V (c.template.support₁.translate (c.base.cell.pos.sub a.offset)) &&
    suppliedOrExternalViewB V (c.template.support₂.translate (c.base.cell.pos.sub a.offset))

def atomsAccountedViewB (V : AtomAssemblyView) : Bool :=
  if (viewExternalReaderPorts (readerView V)).length = 2 then V.all (atomSupportsViewB V)
  else true

theorem atomsAccounted_of_view {S : System} {reader : ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {V : AtomAssemblyView} (hV : AtomAssemblyViewValid S reader atoms address V)
    (h : atomsAccountedViewB V = true)
    (hlen : (externalReaderPorts S reader (cells V)).length = 2) :
    AtomsAccounted S atoms address (cells V) (externalReaderPorts S reader (cells V)) := by
  have hlen' : (viewExternalReaderPorts (readerView V)).length = 2 := by
    simpa only [view_external_eq hV] using hlen
  simp only [atomsAccountedViewB, hlen', ↓reduceIte] at h
  intro c hc a ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvv := hV v hv
  have hva : v.address = some a := hvv.2.2.1.symm.trans ha
  have hT := hvv.2.2.2 a hva
  have hvcheck := List.all_eq_true.mp h v hv
  simp only [atomSupportsViewB, hva, Bool.and_eq_true] at hvcheck
  rw [hT]
  refine ⟨?_, suppliedOrExternal_of_view hV hvcheck.1.2,
    suppliedOrExternal_of_view hV hvcheck.2⟩
  intro h hh
  exact of_decide_eq_true (List.all_eq_true.mp hvcheck.1.1 h hh)

def mandatoryViewSites (c : AtomCellView) (d : Dir) (a : AtomAddress) : List Pos :=
  c.base.cell.pos.add d.step ::
    (c.template.hull.map (fun h => h.pos.add (c.base.cell.pos.sub a.offset))) ++
    [(c.template.support₁.translate (c.base.cell.pos.sub a.offset)).pos,
     (c.template.support₂.translate (c.base.cell.pos.sub a.offset)).pos]

def dockingCellViewB (V : AtomAssemblyView) (c : AtomCellView) (d : Dir) : Bool :=
  match c.address with
  | none => true
  | some a => if c.base.view.weights.edge d = 2 then
      (cells V).any (fun f => decide (f.pos ∈ mandatoryViewSites c d a)) ||
      (decide (cells V = [c.base.cell]) && directions.all (fun e => decide (c.base.readers.edge e ≠ 1)))
    else true

def dockingViewB (V : AtomAssemblyView) : Bool :=
  V.all fun c => directions.all (dockingCellViewB V c)

theorem dockingCertificate_of_view {S : System} {reader : ReaderMask}
    {atoms : Nat → AtomTemplate} {address : Nat → Option AtomAddress}
    {privateClass : Nat → Bool} {V : AtomAssemblyView}
    (hV : AtomAssemblyViewValid S reader atoms address V)
    (hprivate : ∀ t, t < S.tiles.size → ∀ d,
      privateClass (S.edge t d) = true → S.strength (S.edge t d) = 2)
    (h : dockingViewB V = true) :
    DockingCertificate S privateClass reader atoms address (cells V) := by
  intro c hc d hp a ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvv := hV v hv
  have hva : v.address = some a := hvv.2.2.1.symm.trans ha
  have hT := hvv.2.2.2 a hva
  have hw : v.base.view.weights.edge d = 2 :=
    (hvv.1.1.weights d).trans (hprivate v.base.cell.tile hvv.2.1 d hp)
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h v hv) d (Dir.mem_directions d)
  simp only [dockingCellViewB, hva, hw, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with hover | hsingle
  · left
    obtain ⟨f, hf, hs⟩ := List.any_eq_true.mp hover
    refine ⟨f, hf, ?_⟩
    simpa only [mandatoryHostSites, mandatoryViewSites, hT] using of_decide_eq_true hs
  · right
    refine ⟨of_decide_eq_true hsingle.1, ?_⟩
    intro e
    have hn := of_decide_eq_true (List.all_eq_true.mp hsingle.2 e (Dir.mem_directions e))
    cases he : reader v.base.cell.tile e with
    | false => rfl
    | true => exact False.elim (hn ((hvv.1.2 e).mp he))

end LogstarSquare.AtomViewCertificates
