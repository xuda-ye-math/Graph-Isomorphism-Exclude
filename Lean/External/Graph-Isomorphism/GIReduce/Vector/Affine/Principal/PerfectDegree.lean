module

public import GIReduce.Vector.Affine.Principal.PerfectSlots
public import GITheory.Vector.Affine.Principal.SlotLetters

@[expose] public section

/-!
# Degree and letter bounds for a computed perfect layer

The seed quotient on each lifted factor has the same kernel as the
adjoint action. In particular each factor contributes at least two to
the product of algebra dimensions.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace PerfectLayer

open Subgroup

variable {K : N.NormalNode} (u : N.PerfectLayer K)

theorem scalar_kernel : u.U ⊓ N.Scalars = u.B := u.w.kernel

theorem quotient_iff (g : N.G) (hg : g ∈ u.U) :
    u.quotient g = 1 ↔ N.action.adjoint.left g = 1 := by
  change u.quotient g = 1 ↔ g ∈ N.Scalars
  have hm : g ∈ u.U ⊓ N.Scalars ↔ g ∈ N.Scalars := and_iff_right hg
  rw [← hm,u.scalar_kernel]
  exact QuotientGroup.eq_one_iff g

abbrev image (i : u.Index) : Subgroup (N.G ⧸ u.B) := (u.lift i).map u.quotient

noncomputable def imageEquiv (i : u.Index) : u.w.factor i ≃* u.image i :=
  ((u.w.factor i).equivMapOfInjective u.w.S.subtype u.w.S.subtype_injective).trans
    (MulEquiv.subgroupCongr (u.w.lift_image i).symm)

theorem active (i : u.Index) : ∃ g ∈ u.lift i, N.action.act g ∉ N.action.intertwiners ⊤ := by
  obtain ⟨a,ha⟩ := exists_ne (1 : u.w.factor i)
  have hx := (u.imageEquiv i).injective.ne ha
  rw [map_one] at hx
  obtain ⟨g,hg⟩ := u.quotient.subgroupMap_surjective (u.lift i) (u.imageEquiv i a)
  refine ⟨g.val,g.property,fun h => hx ?_⟩
  rw [← hg]
  exact Subtype.ext ((u.quotient_iff g.val (u.w.upper_le i g.property)).mpr
    ((N.action.adjoint_ker _).mpr h))

variable (he : IsField (N.action.intertwiners ⊤))

include he in
theorem degree_two (i : u.Index) : 2 ≤ N.action.slotDegree (u.lift i) :=
  N.action.slotDegree_two he _ (u.active i)

include he in
theorem letters (i : u.Index) {n : ℕ} (e : u.w.factor i ≃* alternatingGroup (Fin n)) :
    n / 5 ≤ N.action.slotDegree (u.lift i) ^ 2 := by
  let q := u.quotient.subgroupMap (u.lift i)
  apply N.action.slot_letters (u.lift i) he (u.lift_center he i) q
    (u.quotient.subgroupMap_surjective _) _ (e.symm.trans (u.imageEquiv i))
  intro g
  exact Subtype.ext_iff.trans (u.quotient_iff g.val (u.w.upper_le i g.property))

variable [DecidableEq P]

include he in
theorem product [Nontrivial N.V] (hs : N.action.Simple) :
    (∏ i : u.Index, N.action.slotDegree (u.lift i)) ≤ N.dimension ^ 2 := by
  rw [N.dimension_eq]
  exact N.action.layer_product he u.lift (u.lift_simple he hs) (u.lift_center he)
    u.lifts_commute Finset.univ

include he in
theorem count [Nontrivial N.V] (hs : N.action.Simple) :
    2 ^ Fintype.card u.Index ≤ N.dimension ^ 2 := by
  have h := Finset.prod_le_prod (s := Finset.univ) (fun i _ => u.degree_two he i)
  simpa only [Finset.prod_const,Finset.card_univ] using h.trans (u.product he hs)

end PerfectLayer
end GI.Vector.Affine.Frame
