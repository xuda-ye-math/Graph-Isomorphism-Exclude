module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.CenterFiber
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Fiber

@[expose] public section

/-!
# Reading the ordered fiber above the first center
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
open Formula First First.Image GI.Faithful Ideals Aggregate

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

theorem centerRowsWord (h : Listed Γ q d A) :
    Word Γ (fun i => Codec.nat.list.put ((Tree.centerRows (A i)).map Fin.val)) := by
  classical
  let n := fun i => (A i).n
  apply Numbering.filtered (fun i z => decide ((A i).c z = (A i).c (A i).first)) h.action.count
  have hb := Subfields.sameCenterBit (h.liftFin n) Sigma.snd (fun i => (A i.1).first)
    (Num.finIndex Γ n) (Num.const _ 0)
  exact hb.congr fun _ => congrArg bit decide_eq_true_eq.symm

theorem centerFiber (h : Listed Γ q d A) :
    FiberRead Γ q d A (fun i => (A i).c (A i).first) (fun i => Tree.centerStab (A i))
      (fun i => Tree.centerCount (A i)) (fun i => Tree.centerFiber (A i)) :=
  FiberRead.ofIndices _ h (fun i => Tree.centerFiber_inj (A i))
    ((centerRowsWord h).congr fun i =>
      congrArg Codec.nat.list.put (Tree.centerFiber_encode (A i)).symm)

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
