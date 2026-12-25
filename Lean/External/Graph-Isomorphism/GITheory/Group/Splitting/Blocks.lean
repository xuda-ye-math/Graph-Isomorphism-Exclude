module

public import GITheory.Group.Simple.BlockAction
public import GITheory.Group.Primitive.Order

@[expose] public section

/-!
# Multiplying orders through a system of blocks

The kernel injects into the product of its actions on the blocks. No
transitivity assumption or equality of fiber sizes is needed. With one
factor saved per nonempty block the power budget telescopes exactly.
-/

namespace GI.Splitting

open GI.RightAction Equiv

variable {G X : Type*} [Group G] [Finite X]
  {ρ : RightAction G X} {r : Setoid X} (hr : ρ.Invariant r)

theorem block_sum [Fintype (Quotient r)] :
    (∑ i : Quotient r, Nat.card (Block i)) = Nat.card X := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r))

theorem block_cost [Fintype (Quotient r)] [Nonempty X] :
    (Nat.card (Quotient r) - 1) + (∑ i : Quotient r, (Nat.card (Block i) - 1)) =
      Nat.card X - 1 := by
  have hp : ∀ i : Quotient r, 0 < Nat.card (Block i) := by
    intro i
    have : Nonempty (Block i) := ⟨⟨i.out,Quotient.out_eq i⟩⟩
    exact Nat.card_pos
  have he : (∑ i : Quotient r, (Nat.card (Block i) - 1)) + Nat.card (Quotient r) =
      Nat.card X := by
    rw [← block_sum (r := r), Nat.card_eq_fintype_card (α := Quotient r)]
    have hc : Fintype.card (Quotient r) = ∑ _ : Quotient r, (1 : ℕ) := by simp
    rw [hc,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hp i)
  have : Nonempty (Quotient r) := Nonempty.map (Quotient.mk r) inferInstance
  have := Nat.card_pos (α := Quotient r)
  omega

omit [Finite X] in
theorem kernel_injective (hρ : Function.Injective ρ.toPerm) :
    Function.Injective (fun x : hr.kernel =>
      fun i : Quotient r => (hr.onKernel i).toPerm.rangeRestrict x) := by
  intro x y he
  have h : x * y⁻¹ ∈ (⊥ : Subgroup hr.kernel) := by
    rw [Subgroup.mem_bot]
    have hh := hr.joint_kernel (x * y⁻¹) (fun i => by
      rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
      exact congrArg Subtype.val (congrFun he i))
    rw [MonoidHom.ker_eq_bot _ hρ,Subgroup.mem_bot] at hh
    exact Subtype.ext hh
  exact mul_inv_eq_one.mp h

theorem order_blocks [Fintype (Quotient r)] [Nonempty X]
    (hρ : Function.Injective ρ.toPerm) {a : ℕ}
    (ht : Nat.card (ρ.onBlocks r hr).toPerm.range ≤ a ^ (Nat.card (Quotient r)-1))
    (hb : ∀ i, Nat.card (hr.onKernel i).toPerm.range ≤ a ^ (Nat.card (Block i)-1)) :
    Nat.card G ≤ a ^ (Nat.card X-1) := by
  have h := Nat.card_le_card_of_injective _ (kernel_injective hr hρ)
  rw [Nat.card_pi] at h
  have hi := h.trans (Finset.prod_le_prod (fun i _ => hb i))
  rw [Finset.prod_pow_eq_pow_sum] at hi
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup hr.kernel,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (ρ.onBlocks r hr).toPerm).toEquiv,
    ← block_cost (r := r),pow_add]
  exact Nat.mul_le_mul ht hi

end GI.Splitting
