module

public import GITheory.LogSquared.Dense.RankOne

@[expose] public section

/-!
# Five blocks supply a large family of full transvections
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}
open Matrix
open scoped MatrixGroups
variable {c d : ℕ}

namespace Block
variable {A : Block F n a} {B : Block F n b} {C : Block F n c}
    (H : Subgroup SL(n,F))

theorem nonzero [Finite F] (W : AddSubgroup (Vec F a))
    (hw : Nat.card F^k < Nat.card W) : ∃ w ∈ W, w ≠ 0 := by
  by_contra! he
  have hb : W = ⊥ := bot_unique fun x hx => AddSubgroup.mem_bot.mpr (he x hx)
  rw [hb,AddSubgroup.card_bot] at hw
  exact hw.not_ge (Nat.one_le_pow _ _ Nat.card_pos)

theorem five [Finite F] {M N P Q : Block F n (2*k)}
    (am : M.get * A.put = 0) (mn : N.get * M.put = 0) (an : N.get * A.put = 0)
    (np : P.get * N.put = 0) (pq : Q.get * P.put = 0) (nq : Q.get * N.put = 0)
    (aq : Q.get * A.put = 0) (ha : k ≤ a)
    (ht : H.index^2 < Nat.card F^(k*(2*k))) :
    ∃ f : Vec F n →ₗ[F] F, f ≠ 0 ∧ a-k < finrank F (directions (natural H) f) := by
  obtain ⟨U,W,hu,hw,h₁⟩ := family H am mn an ha ht
  obtain ⟨Y,Z,hy,hz,h₂⟩ := family H np pq nq (by omega) ht
  obtain ⟨w,hwz,hne⟩ := nonzero Z hz
  have hc : Nat.card F^(2*k) < Nat.card W * Nat.card Y := by
    rw [show 2*k-k = k by omega] at hy
    have hh := Nat.mul_lt_mul_of_lt_of_lt hw hy
    rwa [← pow_add,← two_mul] at hh
  have hd := many H (h := aq) w U fun u h =>
    combine H aq W Y hc u w (h₁ u h) (fun v hv => h₂ v hv w hwz)
  refine ⟨form Q w,form_ne Q w hne,?_⟩
  by_contra! hn
  exact (hu.trans_le hd).not_ge (Nat.pow_le_pow_right Nat.card_pos hn)

end Block
end GI.LogSquared.Dense
