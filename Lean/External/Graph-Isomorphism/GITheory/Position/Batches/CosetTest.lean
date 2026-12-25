module

public import GITheory.Position.Batches.Recombination
public import GITheory.Position.Batches.Scheme

@[expose] public section

/-!
# One saved answer per left coset of each test

The lift of a test element has an inverse in the same algebra by the
section product formula at the inverse. For g in rL, the lift of g is
therefore the lift of r times a unit of the test algebra. No normality
of L or finiteness of the coefficient field is needed for this step.
-/

namespace GI.Position.Batches.Context.Corrections

open Module

universe v

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {U : Submodule F V} {M Y : Subgroup H}
  (E : D.Corrections M U) {L : Subgroup (D.batchGroup M U)} {g r : D.batchGroup M U}

theorem lift_inv_mem (hg : g ∈ L) : (↑(E.lift g)⁻¹ : RowEnd F U) ∈ E.testAlgebra L := by
  obtain ⟨a,ha⟩ := E.lift_mul g g⁻¹
  rw [mul_inv_cancel,E.lift_one,Units.val_one,one_mul] at ha
  have hi : (↑(E.lift g)⁻¹ : RowEnd F U) =
      (E.lift g⁻¹).val * (↑a⁻¹ : induced C U).val := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [← mul_assoc,ha]
    exact congrArg Subtype.val a.mul_inv
  rw [hi]
  exact (E.testAlgebra L).mul_mem (E.lift_mem (L.inv_mem hg))
    (E.induced_le L (↑a⁻¹ : induced C U).property)

def liftUnit (hg : g ∈ L) : (E.testAlgebra L)ˣ :=
  localUnit (E.lift g) (E.lift_mem hg) (E.lift_inv_mem hg)

theorem lift_coset (h : r⁻¹ * g ∈ L) :
    ∃ a : (E.testAlgebra L)ˣ, (E.lift g).val = (E.lift r).val * a.val.val := by
  obtain ⟨d,hd⟩ := E.lift_mul r (r⁻¹ * g)
  rw [mul_inv_cancel_left] at hd
  refine ⟨E.liftUnit h * includeUnit (E.induced_le L) d⁻¹, ?_⟩
  change _ = (E.lift r).val * ((E.lift (r⁻¹ * g)).val * (↑d⁻¹ : induced C U).val)
  rw [← mul_assoc,hd,mul_assoc,show d.val.val * (↑d⁻¹ : induced C U).val = 1 from
    congrArg Subtype.val d.mul_inv,mul_one]

variable (x y : U) (v : H)

theorem passes_of_coset (h : r⁻¹ * g ∈ L) :
    E.passes x y g v (E.testAlgebra L) → E.passes x y r v (E.testAlgebra L) := by
  rintro ⟨a,ha⟩
  obtain ⟨b,hb⟩ := E.lift_coset h
  rw [hb,mul_assoc] at ha
  exact ⟨b*a,ha⟩

theorem passes_coset (h : r⁻¹ * g ∈ L) :
    E.passes x y g v (E.testAlgebra L) ↔ E.passes x y r v (E.testAlgebra L) := by
  refine ⟨E.passes_of_coset x y v h, E.passes_of_coset x y v ?_⟩
  simpa using L.inv_mem h

variable {G X : Type v} [Group G] [DecidableEq X] (w : M →* Wreath G X)
  (s : Scheme) {I : Finset X} {t : ℕ}

theorem saved_tests (g : D.batchGroup M U)
    (hI : I.Nonempty) (ht : I.card ≤ t) (hu : U = D.orbitSpan Y x.val) (hc : D.Commutes Y M)
    (rep : Subgroup (D.batchGroup M U) → D.batchGroup M U)
    (hr : ∀ L ∈ tests w t s, (rep L)⁻¹ * g ∈ L) :
    E.passes x y g v (E.extraFor w t s) ↔
      ∀ L ∈ tests w t s, E.passes x y (rep L) v (E.testAlgebra L) := by
  rw [E.recombine x y g v hu hc _ (tests_nonempty w s hI ht) _ (E.mem_extraFor w t s)]
  exact forall_congr' fun L => forall_congr' fun hl => E.passes_coset x y v (hr L hl)

end GI.Position.Batches.Context.Corrections
