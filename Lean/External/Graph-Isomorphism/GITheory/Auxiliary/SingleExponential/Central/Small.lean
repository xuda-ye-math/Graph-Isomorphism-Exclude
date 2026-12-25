module

public import GITheory.Auxiliary.SingleExponential.Central.Induction
public import GITheory.Auxiliary.SingleExponential.Forest.Domain
public import GITheory.Group.Height.Permutation

@[expose] public section

/-!
# Small representations with prescribed scalars

Reduction to a subgroup with large alternating factors costs at most
242 bits per letter in the index. Its integral mass costs at most
another 256 bits per letter. Induction multiplies the dimensions.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup Subgroup

variable {F G E : Type} [Field F] [Group G] [Group E]

open Forest GI.Height

variable (D : Extension F E G)

structure Action where
  I : Type
  [enum : Fintype I]
  [test : DecidableEq I]
  [inhabited : Nonempty I]
  ρ : E →* GL I F
  prescribed : ∀ z : D.p.ker, ρ z.val = scalar I (D.χ z)

attribute [instance] Action.enum Action.test Action.inhabited

def Transversal.action {D : Extension F E G} {H : Subgroup G}
    (P : Transversal D H) (r : Realization D H.subtype) : Action D where
  I := P.I × r.I
  ρ := P.induced r
  prescribed := P.prescribed r

variable [Finite G]

theorem transversal (H : Subgroup G) : ∃ P : Transversal D H, Nat.card P.I = H.index := by
  classical
  let _ := Fintype.ofFinite (G ⧸ H)
  let t := fun i : G ⧸ H => (D.onto i.out).choose
  have he (i : G ⧸ H) : (D.p (t i) : G ⧸ H) = i :=
    (congrArg (QuotientGroup.mk (s := H)) (D.onto i.out).choose_spec).trans (Quotient.out_eq i)
  refine ⟨⟨G ⧸ H,MulAction.toPermHom G _,t,?_⟩,H.index_eq_card.symm⟩
  intro x i
  rw [map_mul,map_mul,map_inv,mul_assoc]
  apply QuotientGroup.eq.mp
  change (D.p (t (D.p x • i)) : G ⧸ H) = D.p x • (D.p (t i) : G ⧸ H)
  rw [he,he]

variable {X : Type} [Fintype X] [DecidableEq X]
    (π : G →* Equiv.Perm X) (hπ : Function.Injective π)

include hπ

theorem reduce :
    ∃ H : Subgroup G, Series H ∧ H.index ≤ 2 ^ (242 * Fintype.card X) ∧
      mass H ≤ 256 * Fintype.card X := by
  have ha : π.range ≤ (Tree.star X).aut := by rw [Tree.aut_star]; exact le_top
  obtain ⟨U,K,hk,hu⟩ := Tree.reduce ha
  have onto : Function.Surjective (π.subgroupComap K) := by
    intro k
    obtain ⟨g,hg⟩ := hk.group k.property
    exact ⟨⟨g,show π g ∈ K from hg.symm ▸ k.property⟩,Subtype.ext hg⟩
  let e := MulEquiv.ofBijective _ ⟨π.subgroupComap_injective K hπ,onto⟩
  refine ⟨K.comap π,(hu.series hk.valid).transport e.symm,?_,?_⟩
  · rw [Subgroup.index_comap]
    exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (hk.charge.trans
      (Nat.pow_le_pow_right (by decide) ((Tree.star X).cap π.range)))
  · rw [mass.congr e]
    exact (mass.permutation K).trans (Nat.mul_le_mul_left _ (by
      rw [Nat.card_eq_fintype_card]; exact Nat.sub_le _ _))

theorem small [DecidableEq F] : ∃ r : Action D, Nat.card r.I ≤ 2 ^ (498 * Fintype.card X) := by
  obtain ⟨H,hs,hi,hm⟩ := reduce π hπ
  obtain ⟨P,hP⟩ := transversal D H
  obtain ⟨r,hr⟩ := series D H.subtype hs
  refine ⟨P.action r,?_⟩
  change Nat.card (P.I × r.I) ≤ _
  rw [Nat.card_prod,hP]
  apply (Nat.mul_le_mul hi hr).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end GI.Auxiliary.SingleExponential.Central
