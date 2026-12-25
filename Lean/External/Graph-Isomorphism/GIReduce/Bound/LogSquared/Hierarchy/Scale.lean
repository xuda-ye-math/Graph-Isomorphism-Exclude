module

public import GIReduce.Bound.LogSquared.Hierarchy.Install

@[expose] public section

/-!
# Polynomial bounds for the two local allowances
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
variable {A a b x y p : ℕ} (r : Rates) (hA : 4 ≤ A) (hn : N ≤ A^p)

theorem raise (h : x ≤ A^a) (b : ℕ) : x^b ≤ A^(a*b) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left h _

theorem larger (h : 2 ≤ A) (hx : x ≤ A^a) (hy : y ≤ A^b) :
    max x y ≤ A^max a b :=
  max_le (Size.up h hx (le_max_left _ _)) (Size.up h hy (le_max_right _ _))

def mergePower (r : Rates) (p : ℕ) :=
  let v := p * Labels.basisPower r
  let e := max 1 (max 1 (max (v*43) (v*41+1) + 1) + 1) + 1
  let q := max (v*41) ((max (p*4) 1+1)*Factors.route)
  max (max p (max 2 e)) (max p q)

include hA hn in
theorem allowances {fee : ℕ} (hf : fee ≤ A) :
    workLimit fee r N ≤ A^mergePower r p ∧
    callLimit r N ≤ A^mergePower r p := by
  have ht := (by decide : 2 ≤ 4).trans hA
  have hv := raise hn (Labels.basisPower r)
  have hq := raise hv 41
  have hu := Size.one hf
  have he := Size.plus ht hu (Size.plus ht hu (Size.plus ht (raise hv 43) (Size.mul hq hu)))
  have hk := larger ht hq (raise (Size.plus ht (raise hn 4) (Size.one ht)) Factors.route)
  exact ⟨Size.up ht (larger ht hn (larger ht (Size.mul (Size.one hA) hu) he))
      (le_max_left _ _),
    Size.up ht (larger ht hn hk) (le_max_right _ _)⟩


end GI.LogSquared.Wide.Hierarchy
end
