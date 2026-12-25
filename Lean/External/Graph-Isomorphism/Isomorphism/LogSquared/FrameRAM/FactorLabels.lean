module

public import Isomorphism.LogSquared.FrameRAM.GradeLaw
public import Isomorphism.SingleExponential.Auxiliary.Operators.Labels
public import Isomorphism.SingleExponential.Auxiliary.Basis.Residual

@[expose] public section

/-! # Identify the sorted primitive central labels with the abstract factors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting
variable {p : ℕ} [Fact p.Prime] {R : Type} [Ring R] [Algebra (ZMod p) R]
    {I : Type} [DecidableEq I] {K : I → Type} [∀ i, Field (K i)]
    {d : I → ℕ} [∀ i, NeZero (d i)] (e : R ≃+* ProductRing K d)

omit [DecidableEq I] [∀ i, NeZero (d i)] in
def toCenter (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) R] :
    (∀ i, K i) →+* Subalgebra.center (ZMod p) R :=
  (e.symm.toRingHom.comp (scalars K d)).codRestrict _ (by
    intro z
    apply Subalgebra.mem_center_iff.mpr
    intro x
    apply e.injective
    simp only [map_mul,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom,RingEquiv.apply_symm_apply]
    exact Subring.mem_center_iff.mp ((central_iff K d _).mpr ⟨z,rfl⟩) (e x))

omit [DecidableEq I] in
def centerIso (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) R] :
    (∀ i, K i) ≃+* Subalgebra.center (ZMod p) R := by
  refine RingEquiv.ofBijective (toCenter e p) ⟨fun _ _ h =>
    scalars_inj K d (e.symm.injective (congrArg Subtype.val h)),?_⟩
  intro z
  have hz : e z.val ∈ Subring.center _ := by
    apply Subring.mem_center_iff.mpr
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← map_mul,← map_mul,Subalgebra.mem_center_iff.mp z.property y]
  obtain ⟨v,hv⟩ := (central_iff K d _).mp hz
  exact ⟨v,Subtype.ext (e.symm_apply_eq.mpr hv)⟩

def label (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) R] (i : I) : Label R :=
  Center.down (F := ZMod p) ⟨_,(Solvable.single_label (E := K) i).map (centerIso e p)⟩

theorem sent (i : I) : e (label e p i).val = Pi.single i 1 := by
  change e (e.symm (scalars K d (Pi.single i 1))) = _
  rw [RingEquiv.apply_symm_apply]
  funext j
  change Matrix.scalar _ ((Pi.single i (1 : K i)) j) = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,map_one,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h,map_zero,Pi.single_eq_of_ne h]

end Splitting

end GI.LogSquared.FrameRAM
end
