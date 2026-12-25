module

public import GITheory.Algebra.Finite.Solvable.Grow
public import GITheory.Algebra.Finite.Solvable.Cyclic

@[expose] public section

/-!
# Degree charges before irreducibility is known

A finite domain containing the scalar operators suffices in place of a
primitivity hypothesis. Distinct central cosets are separated by the
difference of their commutator operators. This applies to every
intermediate layer in the search.
-/

namespace GI.FiniteAlgebra.Solvable

open GI.Linear GI.Linear.Core Subgroup Module
open scoped commutatorElement IsMulCommutative

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {H : Subgroup (V ≃ₗ[F] V)} {B : Subalgebra F (End F V)}

section Image

variable {Z X : Subgroup H}

theorem different (hz : X ⊓ centralizer (X : Set H) ≤ Z)
    {g k : X} (hne : (g : X ⧸ Z.subgroupOf X) ≠ (k : X ⧸ Z.subgroupOf X)) :
    ∃ a ∈ X, ⁅a,g.val⁆ ≠ ⁅a,k.val⁆ := by
  by_contra! he
  apply hne
  apply QuotientGroup.eq.mpr
  apply Subgroup.mem_subgroupOf.mpr
  apply hz
  refine ⟨(g⁻¹*k).property,Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro a ha
  change a * (g.val⁻¹ * k.val) = g.val⁻¹ * k.val * a
  calc
    _ = g.val⁻¹ * (⁅a,g.val⁆⁻¹ * ⁅a,k.val⁆) * k.val * a := by
      simp only [commutatorElement_def]
      group
    _ = _ := by rw [he a ha]; group

theorem preserves (hc : Z ≤ centralizer (X : Set H)) {b : H} (hb : b ∈ Z)
    (g : X) {T : End F V} (hT : T ∈ weight g) : op H b * T ∈ weight g := by
  intro a ha
  have he : a*b = b*a := mem_centralizer_iff.mp (hc hb) a ha
  have hk : ⁅a,g.val⁆ * b = b * ⁅a,g.val⁆ :=
    mem_centralizer_iff.mp (hc hb) _ (by
      rw [commutatorElement_def]
      exact X.mul_mem (X.mul_mem (X.mul_mem ha g.property) (X.inv_mem ha)) (X.inv_mem g.property))
  have hm : a.val.conj (op H b * T) = a.val.conj (op H b) * a.val.conj T :=
    map_mul (LinearEquiv.conjAlgEquiv F a.val) _ _
  rw [hm,conj_op,he,mul_inv_cancel_right,hT _ ha,← mul_assoc,← map_mul,← hk,map_mul,mul_assoc]

variable [Finite B] [IsDomain B] (hb : ∀ x ∈ Z, op H x ∈ B)
    (hc : Z ≤ centralizer (X : Set H)) (hd : ⁅X,X⁆ ≤ Z) (hz : X ⊓ centralizer (X : Set H) ≤ Z)

include hb hc hd hz

theorem separate_weights {g k : X}
    (hne : (g : X ⧸ Z.subgroupOf X) ≠ (k : X ⧸ Z.subgroupOf X)) :
    ∃ f : End F (End F V), (∀ l : X, ∀ T ∈ weight l, f T ∈ weight l) ∧
      (∀ T ∈ weight k, f T = 0) ∧ (∀ T ∈ weight g, f T = 0 → T = 0) := by
  obtain ⟨a,ha,he⟩ := different hz hne
  have hm (l : X) : ⁅a,l.val⁆ ∈ Z := Subgroup.commutator_le.mp hd a ha _ l.property
  let f := a.val.conj.toLinearMap - LinearMap.mulLeft F (op H ⁅a,k.val⁆)
  have h (l : X) (T : End F V) (ht : T ∈ weight l) :
      f T = op H ⁅a,l.val⁆ * T - op H ⁅a,k.val⁆ * T :=
    congrArg (fun x => x - op H ⁅a,k.val⁆ * T) (ht a ha)
  refine ⟨f,?_,?_,?_⟩
  · intro l T ht
    rw [h l _ ht]
    exact (weight l).sub_mem (preserves hc (hm l) _ ht) (preserves hc (hm k) _ ht)
  · intro T ht
    rw [h k _ ht,sub_self]
  · intro T ht hf
    let u : B := ⟨op H ⁅a,g.val⁆ - op H ⁅a,k.val⁆,B.sub_mem (hb _ (hm g)) (hb _ (hm k))⟩
    have hu : u ≠ 0 := fun e => op_injective.ne he (sub_eq_zero.mp (congrArg Subtype.val e))
    rw [h g _ ht,← sub_mul] at hf
    exact LinearMap.ext fun x => operator_injective B u hu
      ((congrArg (fun v : End F V => v x) hf).trans (map_zero _).symm)

theorem degree_of_domain [Nontrivial V] [Finite V] : Z.relIndex X ≤ (finrank F V)^2 := by
  let _ := Fintype.ofFinite (X ⧸ Z.subgroupOf X)
  let g := fun q : X ⧸ Z.subgroupOf X => q.out
  have hi : LinearIndependent F (fun i => op H (g i).val) := by
    apply linearIndependent_iff'.mpr
    intro s c e i hi
    have hs := independent_of_separation (fun j => weight (g j)) (by
      intro j k hjk
      have hn : (g j : X ⧸ Z.subgroupOf X) ≠ (g k : X ⧸ Z.subgroupOf X) := by
        simpa only [g,Quotient.out_eq] using hjk
      obtain ⟨f,hf,hk,hj⟩ := separate_weights hb hc hd hz hn
      exact ⟨f,fun l => hf (g l),hk,hj⟩) s
      (fun j => c j • op H (g j).val)
      (fun j => (weight _).smul_mem _ (op_mem_weight _)) e i hi
    apply (smul_eq_zero.mp hs).resolve_right
    intro he
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact hv ((g i).val.val.injective
      ((congrArg (fun u : End F V => u v) he).trans (map_zero _).symm))
  change Nat.card (X ⧸ Z.subgroupOf X) ≤ _
  rw [Nat.card_eq_fintype_card,pow_two,← Module.finrank_linearMap F F V V]
  exact hi.fintype_card_le_finrank

end Image

theorem Layer.degree [Nontrivial V] [Finite V] [Finite B] [IsDomain B]
    {f : G →* H} {A E : Subgroup G} (L : Layer f A E)
    (hb : ∀ x ∈ A.map f, op H x ∈ B) : A.relIndex E ≤ (finrank F V)^2 :=
  L.relIndex.symm.le.trans (degree_of_domain hb (commuteWith_image L.central)
    L.bracket L.center_image)

end GI.FiniteAlgebra.Solvable
