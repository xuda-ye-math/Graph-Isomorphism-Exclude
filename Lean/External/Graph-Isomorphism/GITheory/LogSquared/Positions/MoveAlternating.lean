module

public import GITheory.LogSquared.Positions.MoveSingleton
public import GITheory.Abelian.Letters.Embed
public import GITheory.Group.Simple.Subnormal

@[expose] public section

/-!
# Even packets of six letters supply the alternating families
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Family
open GI.Abelian.Letters GI.Simple

abbrev Six := alternatingGroup (Fin 6)

theorem alt_size (n : ℕ) : Nat.card (alternatingGroup (Fin n)) ≤ 2^(n^2) := by
  refine (Subgroup.card_le_of_le (le_top (a := alternatingGroup (Fin n)))).trans ?_
  rw [card_top,Nat.card_perm,Nat.card_fin,pow_two,pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

variable {T : Type} [Group T] {n : ℕ} (e : T ≃* alternatingGroup (Fin n))

def packets : Blocks T (fun _ : Fin (n/6) => Six) (fun _ => Six) where
  put i := e.symm.toMonoidHom.comp (embed (block i))
  faithful i := e.symm.injective.comp (embed_injective _)
  commute := fun _ _ h x y => (embed_disjoint _ _ (block_disjoint h) x y).map e.symm.toMonoidHom
  read _ := MonoidHom.id Six
  onto _ := surjective_id
  central _ := by
    have h : 5 ≤ Nat.card (Fin 6) := by rw [Nat.card_fin]; decide
    have := Alternating.perfect h
    have := alternatingGroup.isSimpleGroup h
    exact center_id

theorem swap_packets (σ : Equiv.Perm (Fin (n/6))) :
    (packets e).Rotates (e.symm (move σ)) σ := by
  intro i
  rw [← MonoidHom.range_comp]
  apply congrArg MonoidHom.range
  apply MonoidHom.ext
  intro x
  change e.symm (move σ) * e.symm (embed (block i) x) * (e.symm (move σ))⁻¹ =
    e.symm (embed (block (σ i)) x)
  rw [← map_inv,← map_mul,← map_mul]
  exact congrArg e.symm (embed_conj _ _ _ (move_apply σ i) x)

theorem alternating_case (h : NaturalAlternating T) : Nonempty (Family T cap cap) := by
  obtain ⟨a,ha,⟨u⟩⟩ := h
  have h₆ : 5 ≤ Nat.card (Fin 6) := by rw [Nat.card_fin]; decide
  have := Alternating.perfect h₆
  have := alternatingGroup.isSimpleGroup h₆
  refine ⟨⟨a/6,by omega,Six,Six,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,packets u,?_,?_,?_⟩⟩
  · exact fun i k => ⟨_,_,Equiv.swap_apply_left i k,swap_packets u (Equiv.swap i k)⟩
  · exact log_generators ((alt_size 6).trans (Nat.pow_le_pow_right (by decide)
      ((by decide : 6^2 ≤ 20282).trans large_cap)))
  rw [Nat.card_congr u.toEquiv]
  have hpos : 0 < Nat.clog 2 (minIndex Six) :=
    Nat.clog_pos (by decide) (embeds_minIndex Six).two_le
  refine (Nat.clog_le_of_le_pow (alt_size a)).trans (le_trans ?_ (Nat.le_mul_of_pos_right _ hpos))
  have h' := Nat.pow_le_pow_left (by omega : a ≤ 11*(a/6)) 2
  rw [mul_pow] at h'
  exact h'.trans (Nat.mul_le_mul_right _ ((by decide : 11^2 ≤ 20282).trans large_cap))

end Family
end Movement

end GI.LogSquared.Positions
end

