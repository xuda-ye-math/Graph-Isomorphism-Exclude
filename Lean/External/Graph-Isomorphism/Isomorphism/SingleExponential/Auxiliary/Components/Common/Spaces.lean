module

public import Isomorphism.SingleExponential.Auxiliary.Components.Common.Test
public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Display

@[expose] public section

/-!
# Recovering the simultaneous spaces from the listed prescriptions

At a leaf, project to its displayed corner and multiply by the
inverse of the prescribed unit. Membership in the local algebra is
a linear preimage. The preimages all use the same source basis.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

variable [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

theorem CommonRAM.rightMult {n : α → ℕ} {C : α → Type} [∀ i, Ring (C i)]
    [∀ i, Algebra (ZMod (p i)) (C i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (C i)}
    (a : Nonunit.Visible Γ b) (x : ∀ i, C i)
    (hx : Word Γ (fun i => vector (b i) (x i))) :
    BasisRAM.Map Γ b b (fun i => LinearMap.mulRight (ZMod (p i)) (x i)) := by
  have s : Shown Γ b := ⟨a.prime,a.size⟩
  refine ⟨s,s,s.collect b (fun i => LinearMap.mulRight (ZMod (p i)) (x i)) ?_⟩
  exact (a.liftFin n).mul _ _ ((s.liftFin n).entry Sigma.snd (Num.finIndex Γ n))
    (hx.liftFin n)

theorem AtLeaf.space {j : ∀ i, (A i).Index} (e : AtLeaf Γ q d A j) (v : View Γ q)
    (u : ∀ i, Common.Values (A i).c)
    (hu : Word Γ (fun i => vector ((q i).localBasis d ((A i).c (j i))).2
      (u i (j i)).val)) :
    Subbasis Γ (fun i => ((q i).sideBasis d).2) (fun i =>
      ((A i).rules.K (j i)).toSubmodule.comap (Common.row (u i) (j i))) := by
  have corner := v.localCorner d _ e.center
  have inv := BasisRAM.inverse corner.algebra (fun i => u i (j i)) hu
  have r := corner.projection.thenMap (CommonRAM.rightMult corner.algebra _ inv)
  refine matching r e.kernel _ ?_
  intro i
  rw [Submodule.range_subtype]
  rfl

namespace Listed

variable (h : Listed Γ q d A)
include h

theorem sideRing : Nonunit.Visible Γ (fun i => ((q i).sideBasis d).2) :=
  restricted h.known.algebra (fun i => ((q i).side d).coeff.val)
    (fun _ => Subtype.val_injective) (h.known.toView.side d)

theorem space (u : ∀ i, Common.Values (A i).c)
    (hu : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, (A (e i)).Index, Num Δ (fun i => (j i).val) →
        Word Δ (fun i => vector ((q (e i)).localBasis d ((A (e i)).c (j i))).2
          (u (e i) (j i)).val)) :
    Subbasis Γ (fun i => ((q i).sideBasis d).2) (fun i => Common.space (A i).rules (u i)) := by
  let S := fun i (j : (A i).Index) =>
    ((A i).rules.K j).toSubmodule.comap (Common.row (u i) j)
  refine CommonRAM.meet (S := S) (h.known.toView.side d).source h.action.count ?_
  intro β Δ e f j hj
  exact (h.leaf f j hj).space (h.known.toView.weaken f) (fun i => u (e i)) (hu f j hj)

theorem joint : Subbasis Γ (fun i => ((q i).sideBasis d).2)
    (fun i => (Common.joint (A i).rules).toSubmodule) := by
  have e : (fun i => (Common.joint (A i).rules).toSubmodule) =
      (fun i => Common.space (A i).rules 1) := funext fun i => Common.homogeneous _
  rw [e]
  apply h.space (fun _ => 1)
  intro β Δ e f j hj
  exact ((h.known.toView.weaken f).localCorner d _ (h.leaf f j hj).center).algebra.one

theorem transfer : Subbasis Γ (fun i => ((q i).sideBasis d).2)
    (fun i => Common.space (A i).rules (A i).rules.V) :=
  h.space _ fun f j hj => (h.leaf f j hj).transfer

theorem anchors (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Subbasis Γ (fun i => ((q i).sideBasis d).2)
      (fun i => Common.space (A i).rules (Common.anchors (A i).rules (g i))) :=
  h.space _ fun f j hj => h.label f j hj _ (Word.weaken hg f)

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
