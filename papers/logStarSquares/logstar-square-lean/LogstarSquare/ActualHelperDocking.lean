import LogstarSquare.FreeHelperPorts
import LogstarSquare.ActiveHelperExceptions
import LogstarSquare.PrivateHelperTransport
import LogstarSquare.ScheduledHelperClosure

/-!
# Exhaustive physical docking of an actual whole free helper

The full legal cut, the actual active chart, and the retained consumed
descendants determine the two possible docking modes. No exclusion of
private or exceptional contacts is an assumption of the classification.
The incoming assembly keeps its actual translation and list order.
-/

namespace LogstarSquare.Compiler
open Generated Ports PrivateAtoms ReaderAttachment PrimitiveDAG
open ActiveCharts ActiveHelperExceptions RecursiveOccurrences SmallExceptionalBudget
open ExceptionalHostCut
open ActiveInterfaceSeparation

inductive ActualHelperDocking (n s : Nat) (H A : Assembly) : Prop where
  | readers {root : Block} {rest : List Block}
      (certificate : RootCertificate (fullCompilerSystem n s) (compilerReaderB n)
        (compilerAtom n) (compilerAtomAddress n) A root rest)
      (supplied : ∀q∈externalReaderPorts (fullCompilerSystem n s) (compilerReaderB n) A,
        Supplies (fullCompilerSystem n s) H q)
  | privateMate {a b : Cell} {d : Dir} {addr : AtomAddress}
      (singleton : A=[a]) (host : b∈H)
      (privateFace : compilerPrivate n ((fullCompilerSystem n s).edge a.tile d)=true)
      (positive : 0<contact (fullCompilerSystem n s) a b d)
      (inputFree : ∀e,compilerReaderB n a.tile e=false)
      (address : compilerAtomAddress n a.tile=some addr)
      (ownedBefore : OwnedAt (fullCompilerSystem n s) H (compilerAtom n addr.atom)
        (a.pos.sub addr.offset))

/-- Actual legal free/host mergers have either two physically supplied
external reader ports or one input-free private mate whose complete support
hull is already owned by the old host. -/
theorem actual_helper_docking {n s j k : Nat} {p : ColumnPlan.Plan}
    {H A F : Assembly} (state : ActiveChart n s j p H)
    (hEnvelope : RawEnvelopeOf state)
    (forest : OccurrenceForest n s H (j+1)) (consumed : ConsumedDescendants forest)
    (hj : j<levelCount n) (hk : k<levelCount n) (htau : 16*n≤2*s)
    (hPalette : ∀b∈H,b.tile<nativeTileLimit n (j+1))
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H)
    (hF : F∈freeInventory) (v : Pos)
    (hperm : A.Perm (translate v (TileEmbedding.shift (atomTileOffset n k) F)))
    (hWA : wellFormedB (fullCompilerSystem n s) A=true)
    (hdis : disjointB H A=true)
    (hcut : (fullCompilerSystem n s).tau≤cut (fullCompilerSystem n s) A H) :
    ActualHelperDocking n s H A := by
  classical
  have hdis' : disjointB A H=true := disjoint_symm hdis
  by_cases hp : ∃a∈A,∃b∈H,∃d,
      compilerPrivate n ((fullCompilerSystem n s).edge a.tile d)=true ∧
        0<contact (fullCompilerSystem n s) a b d
  · obtain ⟨a,ha,b,hb,d,hprivate,hpositive⟩ := hp
    obtain ⟨hsingle,hfree,addr,haddr,ho⟩ := fullCompiler_private_helper_owned_before
      hk hF v hperm hWA state.wellFormed hOwn hdis' ha hb d hprivate hpositive
    exact .privateMate hsingle hb hprivate hpositive hfree haddr ho
  · have hprivate : NoPrivateContacts n s A H := by
      intro a ha b hb d he
      apply Nat.eq_zero_of_not_pos
      intro hc
      exact hp ⟨a,ha,b,hb,d,he,hc⟩
    have hlarge : NoLargeContacts n s k A H :=
      legal_helper_no_large_contacts state hEnvelope forest consumed hj hk htau
        hPalette hSat hOwn hF v hperm hdis hcut
    obtain ⟨hsup,root,rest,hcert⟩ := free_helper_docks_with_certificate hk htau hF v hperm
      hWA state.wellFormed hSat hdis' hprivate hlarge hcut
    exact .readers hcert hsup

/-- Both exhaustively classified docking modes preserve ownership and
reader saturation on the complete actual union. -/
theorem ActualHelperDocking.append_invariants {n s : Nat} {H A : Assembly}
    (h : ActualHelperDocking n s H A)
    (hWhole : wellFormedB (fullCompilerSystem n s) (H++A)=true) (hH : H≠[])
    (hSat : ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) H)
    (hOwn : OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) H) :
    ReaderSaturated (fullCompilerSystem n s) (maskRoles (compilerReaderB n)) (H++A) ∧
      OwnsAtoms (fullCompilerSystem n s) (compilerAtom n) (compilerAtomAddress n) (H++A) := by
  cases h with
  | readers hcert hsup => exact hcert.compiler_whole_invariants hWhole hH hSat hOwn hsup
  | @privateMate a b d addr hsingle hb he hc hfree haddr ho =>
      rw [hsingle]
      refine ⟨readerSaturated_append_input_free hSat (fun e he=>?_),?_⟩
      · change compilerReaderB n a.tile e=true at he
        rw [hfree e] at he
        contradiction
      · intro c hc z hcz
        rcases List.mem_append.mp hc with hc | hc
        · exact (hOwn c hc z hcz).mono (fun _ hm=>List.mem_append_left _ hm)
        · have hca := List.mem_singleton.mp hc
          subst c
          have hza : z=addr := Option.some.inj (hcz.symm.trans haddr)
          subst z
          exact ho.mono (fun _ hm=>List.mem_append_left _ hm)

end LogstarSquare.Compiler
