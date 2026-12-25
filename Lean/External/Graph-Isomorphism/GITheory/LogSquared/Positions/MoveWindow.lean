module

public import GITheory.LogSquared.Positions.MovePlane
public import GITheory.LogSquared.Models.Diagonal

@[expose] public section

/-!
# One dimension estimate covers small ranks and all larger linear windows
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Pack
open Matrix Equiv GI.ClassicalGroup
open scoped MatrixGroups
variable {F E T : Type} [Field F] [Field E] [Group T] {r n : ℕ}


open GI.Simple Family

theorem bits {m a w : ℕ} (h : m ≤ a^w) :
    Nat.clog 2 m ≤ w * Nat.clog 2 a := by
  rw [mul_comm]
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact h.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) a) _)

variable [Finite F] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

set_option exponentiation.threshold 2048 in
theorem root (h : BoundedRoot.{0,0} T 1024) : Nonempty (Family T cap cap) := by
  obtain ⟨s,hs,hl⟩ := h.generators
  apply singleton _ ⟨s,hs,hl.trans ((by decide : 2+2*1024 ≤ 20282).trans large_cap)⟩
  intro d hd
  exact (h.order hd).trans (Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le hd.two_le)
    ((by decide : 2*1024 ≤ 20282).trans large_cap))

omit [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem many (hr : 0 < r) (u : SpecialLinearGroup (Rows r) F →* T) (hu : Injective u)
    (ht : Nat.card T ≤ Nat.card F ^ (4096 * r^2)) : Nonempty (Family T cap cap) := by
  obtain ⟨K,_,_,e,he,hK⟩ := extension F 2
  have hq : 4 ≤ Nat.card K := by
    rw [hK]
    exact Nat.pow_le_pow_left (show 2 ≤ Nat.card F from Finite.one_lt_card) 2
  have := LinearRoot.perfect (ι := Fin 2) (F := K) (Or.inr hq)
  have := ProjectiveSpecialLinearGroup.rank_two_simple hq
  refine ⟨⟨r,hr,SL(2,K),PSL(2,K),inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,planes u hu e he,?_,three K,?_⟩⟩
  · exact fun i j => ⟨_,_,Equiv.swap_apply_left i j,rotate u hu e he (Equiv.swap i j)⟩
  have hk : Nat.card F ≤ Nat.card K := by
    rw [hK]
    exact Nat.le_self_pow (by decide) _
  have hf := hk.trans (field_price (E := K))
  have hx := ht.trans (Nat.pow_le_pow_left hf _)
  rw [← pow_mul] at hx
  refine (bits hx).trans ?_
  apply Nat.mul_le_mul_right
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ ((by decide : 2*4096 ≤ 20282).trans large_cap)

set_option exponentiation.threshold 1024 in
theorem window (hn : 2 ≤ n) (p : SL(n,F) →* T) (hp : p.ker ≤ center _)
    (ht : Nat.card T ≤ Nat.card F ^ (64*n^2)) : Nonempty (Family T cap cap) := by
  by_cases h : 5 ≤ n
  · let m := (n-1)/4
    have h₁ : 0 < m := by unfold m; omega
    have h₂ : n ≤ 8*m := by unfold m; omega
    obtain ⟨u,hu⟩ := pack_injective p hp (show 4*m < n by unfold m; omega)
    apply many h₁ u hu
    refine ht.trans (Nat.pow_le_pow_right Nat.card_pos ?_)
    exact (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h₂ 2)).trans_eq (by ring)
  obtain ⟨u,hu⟩ := Models.pad F (by omega : 2*1 ≤ n)
  let e : Fin 2 ≃ Pair 1 := Fintype.equivOfCardEq (by simp [Pair])
  let v := SpecialLinearGroup.reindex F e
  apply root
  apply BoundedRoot.of_field (LinearRoot.central (u.comp v.toMonoidHom)
    (hu.comp v.injective) p hp)
  have hn' : n ≤ 4 := Nat.le_of_lt_succ (lt_of_not_ge h)
  exact ht.trans (Nat.pow_le_pow_right (Nat.card_pos (α := F))
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hn' 2)))

end Pack
end Movement

end GI.LogSquared.Positions
end

