module

public import GIReduce.Auxiliary.SingleExponential.Components.Subfields.Center
public import Isomorphism.SingleExponential.Auxiliary.Components.Common.Test
public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Display
public import Isomorphism.SingleExponential.Auxiliary.Operators.Labels

@[expose] public section

/-!
# Computing center closures and enlarging proper demands in RAM

Given visible multiplication in a corner basis and a subbasis for a
subalgebra `E`, multiplying the canonical center rows by the rows of `E`
and reducing gives the subbasis of `centerClosure E`. Comparing its rank
with the corner dimension decides properness, and in the proper case
replaces each leaf kernel by its center closure while preserving all
displayed witnesses.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Subfields

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

section CornerClosure

variable {α : Type} {Γ : Context α} {p m : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i)}

/-- Canonical subbasis of the center of an algebra with visible multiplication. -/
theorem centerSubbasis (h : Nonunit.Visible Γ b) :
    Subbasis Γ b (fun i => (Subalgebra.center (ZMod (p i)) (A i)).toSubmodule) := by
  have f := BasisRAM.centerMap h
  have hspan : ∀ i, rowSpan (ZMod (p i))
      ((axes (GI.Auxiliary.Residue.Center.basis (b i))).gens.map
        (Subalgebra.center (ZMod (p i)) (A i)).val.toLinearMap) =
      (Subalgebra.center (ZMod (p i)) (A i)).toSubmodule := by
    intro i
    rw [row_span_map, (axes _).spans, Submodule.map_top]
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact reduced f.target _ _ hspan f.images

/-- Canonical subbasis of `centerClosure E` from visible multiplication and a subbasis of `E`. -/
theorem centerClosureSubbasis (h : Nonunit.Visible Γ b)
    {E : ∀ i, Subalgebra (ZMod (p i)) (A i)}
    (hE : Subbasis Γ b (fun i => (E i).toSubmodule)) :
    Subbasis Γ b (fun i => (centerClosure (E i)).toSubmodule) := by
  have hZ := centerSubbasis h
  have hprod := BasisRAM.products h
    (fun i => Common.rows (b i) (Subalgebra.center (ZMod (p i)) (A i)).toSubmodule)
    (fun i => Common.rows (b i) (E i).toSubmodule)
    (CommonRAM.rows hZ) (CommonRAM.rows hE)
  exact reduced ⟨h.prime, h.size⟩ _ (fun i => closureRows (b i) (E i))
    (fun i => closureRows_span (b i) (E i)) hprod

/-- Observable fullness bit for `centerClosure E = ⊤`. -/
theorem centerClosureTop (h : Nonunit.Visible Γ b)
    {E : ∀ i, Subalgebra (ZMod (p i)) (A i)}
    (hE : Subbasis Γ b (fun i => (E i).toSubmodule)) :
    Num Γ (fun i => bit (centerClosure (E i) = ⊤)) :=
  topTest (fun i => centerClosure (E i)) (centerClosureSubbasis h hE)

end CornerClosure

section DemandEnlarge

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

/-- Observable bit testing whether the first leaf kernel has full center closure. -/
theorem firstCenterClosureTop (h : Listed Γ q d A) :
    Num Γ (fun i => bit (centerClosure ((A i).rules.K (A i).first) = ⊤)) := by
  have h0 : Num Γ (fun i => ((A i).first).val) := Num.const Γ 0
  have leaf := h.atRow (fun i => (A i).first) h0
  have corner := h.known.toView.localCorner d (fun i => (A i).c (A i).first) leaf.center
  exact centerClosureTop corner.algebra leaf.kernel

/-- Physical replay of `enlargeDemand` when every first leaf has proper center closure. -/
theorem listedEnlarge (h : Listed Γ q d A)
    (hproper : ∀ i, centerClosure ((A i).rules.K (A i).first) ≠ ⊤) :
    Listed Γ q d (fun i => enlargeDemand (A i) (hproper i)) where
  known := h.known
  action := h.action
  leaf {_β _Δ e} inc j hj := by
    have leaf := h.leaf inc j hj
    have corner := (h.known.toView.weaken inc).localCorner d
      (fun i => (A (e i)).c (j i)) leaf.center
    exact ⟨leaf.center, centerClosureSubbasis corner.algebra leaf.kernel, leaf.transfer⟩
  label {_β _Δ e} inc j hj g hg := h.label inc j hj g hg

end DemandEnlarge

end GI.RAM.Auxiliary.SingleExponential.Components.Subfields
