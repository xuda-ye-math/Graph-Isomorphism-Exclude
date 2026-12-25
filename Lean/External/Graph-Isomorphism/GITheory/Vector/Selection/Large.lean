module

public import GITheory.Vector.Selection.Family
public import GITheory.Table.Block.Order
public import GITheory.Group.Simple.Subnormal

@[expose] public section

/-!
# Large branching in the nonabelian composition-factor class

Only nonabelian simple sections need embed in the symmetric group
of degree d. The parent index is paid separately from the size of
its permutation image.
-/

namespace GI.Selection

open Equiv

variable {G X : Type} [Group G] {d n : ℕ}

theorem index_stabilizer [Finite X] (ρ : RightAction G X) (x : X) :
    (ρ.stabilizer x).index ≤ Nat.card X := by
  rw [Subgroup.index_eq_card]
  let f (q : G ⧸ ρ.stabilizer x) := ρ.act x q.out⁻¹
  apply Nat.card_le_card_of_injective f
  intro p q he
  have h : p.out⁻¹*q.out ∈ ρ.stabilizer x := by
    rw [RightAction.mem_stabilizer,ρ.act_mul,show ρ.act x p.out⁻¹ = ρ.act x q.out⁻¹ from he,ρ.inv_act]
  exact (Quotient.out_eq p).symm.trans ((QuotientGroup.eq.mpr h).trans (Quotient.out_eq q))

def Sizes (d : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (S : Type) [Group S] [IsSimpleGroup S], IsSection G S → ¬ IsMulCommutative S →
    Nat.card S ≤ d.factorial

theorem Sizes.subgroup (h : Sizes d G) (U : Subgroup G) : Sizes d U :=
  fun S _ _ hs => h S (hs.along_injective U.subtype U.subtype_injective)

theorem Sizes.of_gamma (h : Gamma d G) : Sizes d G := by
  intro S _ _ hs hn
  obtain ⟨f,hf⟩ := h.2 S hs hn
  simpa only [Nat.card_perm,Nat.card_fin] using Nat.card_le_card_of_injective f hf

theorem Sizes.of_log {t : ℕ}
    (h : ∀ (S : Type) [Group S] [IsSimpleGroup S], IsSection G S → ¬ IsMulCommutative S →
      Nat.card S ≤ 2^t) : Sizes (t+1) G := by
  intro S _ _ hs hn
  refine (h S hs hn).trans ?_
  clear h
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ',Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem missing (ρ : RightAction G (Fin n)) (hd : 5 ≤ d) (hn : d < n) (h : Sizes d G) :
    ¬ alternatingGroup (Fin n) ≤ ρ.toPerm.range := by
  intro ha
  have hc : 5 ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; omega
  have hs : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup hc
  have hp : Group.IsPerfect (alternatingGroup (Fin n)) := Alternating.perfect hc
  have hna : ¬ IsMulCommutative (alternatingGroup (Fin n)) :=
    fun e => top_ne_bot (Group.IsPerfect.commutator_eq_top.symm.trans ((commutator_eq_bot_iff _).mpr e))
  have hsection := (IsSection.of_surjective (MonoidHom.id (alternatingGroup (Fin n)))
    Function.surjective_id).along_injective (Subgroup.inclusion ha) (Subgroup.inclusion_injective ha)
  have he := h _ (hsection.along_surjective _ ρ.toPerm.rangeRestrict_surjective) hna
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h₂ := two_mul_nat_card_alternatingGroup (α := Fin n)
  rw [Nat.card_perm,Nat.card_fin] at h₂
  have h₃ := Nat.factorial_le hn
  rw [Nat.factorial_succ] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 2 < d+1 by omega) (Nat.factorial_pos d)
  omega

theorem primitive_price (ρ : RightAction G (Fin n)) (hd : 5 ≤ d) (hn : d < n)
    (h : Sizes d G) (hp : ρ.Primitive) :
    Nat.card ρ.toPerm.range ≤ 2^(97*n) := by
  simpa only [Nat.card_fin] using ρ.primitive_order hp (missing ρ hd hn h)

end GI.Selection
