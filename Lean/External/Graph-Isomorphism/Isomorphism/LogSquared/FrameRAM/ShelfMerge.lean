module

public import Isomorphism.LogSquared.FrameRAM.ShelfFold
public import GIMachine.Auxiliary.SingleExponential.Scan

@[expose] public section

/-! # Merge every successful quotient branch and compress once -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Wide.Wire.CoordinatePlay
open Blocks
namespace Shelf

variable {c : α → Book}

open Coupling
variable (h : View Γ c)
    {F : ∀ i, ∀ q : Pair (c i).G, q.Reply}
    (s : PrefixRead.Service Γ (fun i => (c i).act) F)
    (ks : ∀ i, List (c i).G) (hk : PermList Γ (fun i => (ks i).map (c i).act))
    (g : ∀ i, (c i).H) (hg : Scan.Table Γ (fun i => (c i).perm (g i)))
include h

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Wide.Wire.CoordinatePlay
variable (xs : ∀ i, List (c i).H)
    (hx : PermList Γ (fun i => (xs i).map (c i).perm))
    (test : ∀ i, List (c i).G → (c i).G → Bool)
    (ok : ∀ i, MembershipSpec (test i))
include s hk hx ok

theorem View.merge :
    Word Γ (fun i => (c i).reply (GI.Position.BudgetTest.shorten (test i)
      (GeneratorCoset.mergeSuccesses (successList (c i).D (xs i) (c i).P (List.finRange (c i).m)
        (c i).table (ks i) (c i).τ (F i))))) := by
  let m := fun i => (xs i).length
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hw := Atom.Probe.entries (l := xs) (f := fun i => (c i).perm) hx s.width
  have v := (h.pull inc).branch (s.pull inc) (fun t => ks t.1) (hk.liftFin m)
    (fun t => (xs t.1).get t.2) hw
  have r := s.unionMap xs (fun i => (c i).answer (F i) (ks i))
    (Atom.Probe.count (l := xs) (f := fun i => (c i).perm) hx) v
  refine ScanRAM.shorten (fun i => (c i).act) s.faithful s.width test ok _ ?_
  apply r.congr
  intro i
  simp only [GeneratorCoset.merge, List.filterMap_map, Function.id_comp,
    successList, Book.answer]

end Shelf

end GI.LogSquared.FrameRAM
end
