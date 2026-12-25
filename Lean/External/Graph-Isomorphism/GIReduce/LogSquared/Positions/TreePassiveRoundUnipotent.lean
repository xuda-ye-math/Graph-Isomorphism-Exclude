module

public import GIReduce.LogSquared.Positions.TreePassiveRoundActionKernel

@[expose] public section

/-!
# Silent action on consecutive factors forces a uniform primary exponent
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.FiniteAlgebra Movement
variable {B E V : Type} [Group B] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E B V) (Y D : Subgroup B) {n : ℕ} (L : Flag ρ Y n)
    (silent : ∀ j : Fin n, Silent ρ D (L.term j.castSucc) (L.term j.succ))

include silent in
theorem silent_nil {x : B} (hx : x ∈ D) :
    (ρ.act x - 1 : Module.End E V)^n = 0 := by
  let f : Module.End E V := ρ.act x - 1
  have hi (j : Fin (n+1)) : ∀ v ∈ L.term j, (f^j.val) v = 0 := by
    induction j using Fin.induction with
    | zero =>
      rw [L.first]
      intro v hv
      rw [show v = 0 from hv,map_zero]
    | succ i ih =>
      intro v hv
      rw [Fin.val_succ,pow_succ,mul_apply_eq_comp]
      exact ih _ (silent i x hx v hv)
  have h := hi (Fin.last n)
  rw [L.last] at h
  exact LinearMap.ext fun v => h v (Submodule.mem_top)

theorem action_power (x : B) (k : ℕ) : ρ.act (x^k) = (ρ.act x : Module.End E V)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact LinearMap.ext ρ.act_one
  | succ k ih =>
    rw [pow_succ,pow_succ']
    exact LinearMap.ext fun v => by rw [ρ.act_mul,ih,mul_apply_eq_comp]

include silent in
theorem silent_primary {p : ℕ} [Fact p.Prime] [CharP E p] {x : B} (hx : x ∈ D) (v : V) :
    ρ.act (x^(p^n)) v = v := by
  cases subsingleton_or_nontrivial V with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    let _ : CharP (Module.End E V) p :=
      charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective E (Module.End E V)) p
    have hn : n ≤ p^n :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
    have h := pow_eq_zero_of_le hn (silent_nil ρ Y D L silent hx)
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _),one_pow,sub_eq_zero] at h
    rw [action_power,h]
    rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

