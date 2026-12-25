module

public import GIReduce.LogSquared.Tables.Retain

@[expose] public section

/-!
# A supported linear block with a telescoping dimension loss

We allow the final block to have dimension zero. This includes the
range in which the entire matrix group already fits the index budget.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

open GI.LogSquared.Dense
variable {l k : ℕ}

variable [Finite F]

def baseLoss : ℕ := 20000
def indexLoss : ℕ := 10000

def Core (H : Subgroup SL(m,F)) : Prop :=
  ∃ k ≤ m, ∃ P : Block F m k, Supports H P ∧
    Nat.card F^(m*m) ≤ Nat.card F^(k*k) * (Nat.card F^m)^baseLoss * H.index^indexLoss

omit [Finite F] in
theorem trivial_core (H : Subgroup SL(m,F))
    (h : Nat.card F^(m*m) ≤ (Nat.card F^m)^baseLoss * H.index^indexLoss) : Core H := by
  let P : Block F m 0 := ⟨0,0,by ext i; exact Fin.elim0 i⟩
  refine ⟨0,Nat.zero_le _,P,?_,by simpa using h⟩
  intro X
  exact ⟨1,H.one_mem,by simp [extend,P]⟩

theorem entire_core : Core (⊤ : Subgroup SL(m,F)) := by
  refine ⟨m,le_rfl,entire F m,full,?_⟩
  rw [Subgroup.index_top,one_pow,mul_one]
  exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow baseLoss _ (Nat.one_le_pow m _ Nat.card_pos))

theorem return_core (τ : RightAction SL(m,F) (Fin n)) (i : Fin n) (z : Frame F m)
    (hz : Frame.fits τ i z) (h : Core ((Frame.nextAction τ z).stabilizer i)) :
    Core (τ.stabilizer i) := by
  obtain ⟨k,hk,P,hp,hc⟩ := h
  refine ⟨k,hk.trans z.smaller_dim.le,join z.surviving P,Frame.retain τ i z hp,?_⟩
  let q := Nat.card F
  have hq : 0 < q := Nat.card_pos
  let t := ((Frame.nextAction τ z).stabilizer i).index
  calc
    q^(m*m) ≤ q^(z.rest*z.rest+z.left*z.rest*3) := Nat.pow_le_pow_right hq z.squares
    _ = q^(z.rest*z.rest) * (q^(z.left*z.rest))^3 := by rw [pow_add,pow_mul q _ 3]
    _ ≤ q^(k*k) * (q^z.rest)^baseLoss * t^indexLoss * (q^(z.left*z.rest))^indexLoss :=
      Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.one_le_pow _ q hq) (by decide : 3 ≤ indexLoss))
    _ = q^(k*k) * (q^z.rest)^baseLoss * (t*q^(z.left*z.rest))^indexLoss := by
      rw [mul_pow,← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right hq z.smaller_dim.le) _))
      (Nat.pow_le_pow_left (Frame.price τ i z hz) _)

end GI.LogSquared.Star.Linear
