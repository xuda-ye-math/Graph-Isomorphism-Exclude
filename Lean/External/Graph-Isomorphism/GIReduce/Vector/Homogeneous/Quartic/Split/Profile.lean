module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Split.Child
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Attachment

@[expose] public section

/-!
# The new preliminary top and its accounting

The top is the joint image on the old top and on block labels. Its
order is bounded using a set of representatives of the old top, without
charging a fresh copy of that top for each synchronized row.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split
open Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I)

open GI.Faithful.Ordinary.Frame.Mixed GI.Bound

abbrev topAndBlocks := A.top.prod S.τ.toPerm

abbrev blockKernelImage := (S.τ.toPerm.comp A.top.ker.subtype).range

def jointProjection : Types.Projection S.core (A.topAndBlocks S).range where
  π := (A.topAndBlocks S).rangeRestrict
  kernel := by rw [MonoidHom.ker_rangeRestrict, topAndBlocks, MonoidHom.ker_prod]
  lift := Function.surjInv (A.topAndBlocks S).rangeRestrict_surjective
  right_inv := Function.rightInverse_surjInv _

theorem joint_card [Finite I] :
    Nat.card (A.topAndBlocks S).range ≤ Nat.card A.Q * Nat.card (A.blockKernelImage S) := by
  let l := A.topProjection.lift
  let f : A.Q × (A.blockKernelImage S) → A.Q × Equiv.Perm I :=
    fun z => (z.1,S.τ.toPerm (l z.1) * z.2.val)
  have h : (A.topAndBlocks S).range ≤ (Set.range f : Set (A.Q × Equiv.Perm I)) := by
    rintro _ ⟨g,rfl⟩
    have hk : (l (A.top g))⁻¹ * g ∈ A.top.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,show A.top (l (A.top g)) = A.top g from
        A.topProjection.right_inv _,inv_mul_cancel]
    let z : A.top.ker := ⟨_, hk⟩
    refine ⟨⟨A.top g,(S.τ.toPerm.comp A.top.ker.subtype).rangeRestrict z⟩,?_⟩
    refine Prod.ext rfl ?_
    change S.τ.toPerm (l (A.top g)) * S.τ.toPerm ((l (A.top g))⁻¹ * g) = S.τ.toPerm g
    rw [← map_mul,mul_inv_cancel_left]
  rw [← Nat.card_prod]
  exact (Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)).trans
    (Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective)

variable [Fintype I]

def TopBound : Prop :=
  Nat.clog 2 (Nat.card (A.blockKernelImage S)) ≤
    32 * CurrentTop.eta d * Nat.clog 2 (Fintype.card I)

theorem joint_log (h : A.TopBound S) :
    Nat.clog 2 (Nat.card (A.topAndBlocks S).range) ≤ Nat.clog 2 (Nat.card A.Q) +
      32 * CurrentTop.eta d * Nat.clog 2 (Fintype.card I) :=
  (Nat.clog_mono_right _ (A.joint_card S)).trans
    ((Monomial.log_product _ _).trans (Nat.add_le_add_left h _))

abbrev factors (i : I) := ↥(S.R A.topProjection i)

instance factorFinite (i : I) : Finite (A.factors S i) :=
  Finite.of_surjective _ (S.project A.topProjection i).rangeRestrict_surjective

def attachment :=
  Preliminary.state (A.factors S) (fun _ => Vector.bits p (u / Fintype.card I))
    (A.topAndBlocks S).range w (t + Fintype.card I + Fintype.card I * w) (t + Fintype.card I)

theorem attachment_mass (hb : 2 ≤ Fintype.card I) :
    (A.attachment S).mass = A.profile.mass := by
  change Preliminary.total (fun _ : I => Vector.bits p (u / Fintype.card I)) = Vector.bits p u
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  rw [Preliminary.total,Finset.sum_const,Finset.card_univ,smul_eq_mul,Vector.bits,Vector.bits,
    ← Nat.mul_assoc,A.degree_partition S i]

theorem attachment_edge (models : GI.CFSG.Factors)
    (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor) {e : ℕ} (he : 0 < e)
    (hb : 2 ≤ Fintype.card I) (h : A.TopBound S) :
    Edge d e A.profile (A.attachment S) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  exact Vector.attachment (A.factors S) models est (S.R_section A.topProjection)
    he (Fact.out : p.Prime).one_lt A.positive (A.degree_positive S i) (A.degree_partition S i).le
    (le_refl _) (A.joint_log S h)

theorem attachment_admissible (i : I) :
    Preliminary.Admissible (S.J A.topProjection i) (Vector.bits p (u / Fintype.card I)) := by
  obtain ⟨D, _, hD⟩ := A.model
  have h : u / Fintype.card I = D.degree S i := by rw [D.degree_eq,hD]
  rw [h]
  apply D.admissible S A.topProjection
  rw [Nat.card_zmod]
  exact Nat.le_pow_clog (by decide) _

end GI.Vector.Homogeneous.Relative
