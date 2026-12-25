module

public import GIReduce.Bound.LogSquared.Hierarchy.Scale

@[expose] public section

/-!
# Polynomial loss across the hierarchy, with no fee in the request count
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Hierarchy
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.Series
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

open Factors.FirstLayer
variable {A : ℕ} (r : Rates) (hA : 4 ≤ A) (hn : N ≤ A)

def primitivePower (r : Rates) :=
  max (mergePower r massPower * 61) (mergePower r 1)

def totalPower (r : Rates) :=
  let a := max 1 (primitivePower r) + 1
  let b := max 1 (max 1 a + 1) + 1
  max (1 + (max 1 (3 + b) + 1)) 3 + 1

include hA hn in
theorem powers (hf : fee ≤ A) :
    price .work r N fee ≤ A^totalPower r ∧ price .calls r N fee ≤ A^totalPower r := by
  have ht := (by decide : 2 ≤ 4).trans hA
  have h₀ := Size.one ((Nat.zero_le 2).trans ht)
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans ht)
  have h₂ := Size.one hn
  have hu := Size.one hf
  obtain ⟨hw,hq⟩ := allowances r hA h₂ hf
  obtain ⟨hw',hq'⟩ := allowances r hA (Nat.pow_le_pow_left hn massPower) hf
  have eh : Labels.effort r N fee ≤ A^mergePower r 1 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have eq : Factors.calls r N ≤ A^mergePower r 1 := (le_max_right _ _).trans hq
  have ew := Size.plus ht hu (larger ht (raise hw' 61) eh)
  have ec := Size.up ht (larger ht (raise hq' 61) eq)
    ((le_max_right 1 (primitivePower r)).trans (Nat.le_succ _))
  have outer {x z : ℕ} (hx : x ≤ A^1) (hz : z ≤ A^(max 1 (primitivePower r) + 1)) :=
    Size.mul h₂ (Size.plus ht hx (Size.mul (Nat.pow_le_pow_left hn 3)
      (Size.plus ht hx (Size.plus ht hx hz))))
  exact ⟨Size.plus ht (outer hu ew) (Size.mul (Size.add ht h₂ h₁) hu),
    Size.plus ht (outer h₀ ec) (Size.up ht h₂ (by decide : 1 ≤ 3))⟩

include hA hn in
theorem requests : price .calls r N fee ≤ A^totalPower r :=
  (powers 0 r hA hn (Nat.zero_le _)).2


end GI.LogSquared.Wide.Hierarchy
end
