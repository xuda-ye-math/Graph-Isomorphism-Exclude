module

public import GIReduce.Bound.LogSquared.Series.Image

@[expose] public section

/-!
# Solving a primitive table without an image-order test
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

open GI.ChiefStep
variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (r : Rates) (hd : 5 ≤ d)

open Factors.FirstLayer
variable (hp : ρ.Primitive) (hn : n ≤ N) (M : Cells H n)

def primitive : Dialogue F c w u (Answer H) :=
  letI : Decidable (IsMulCommutative (piece D ρ hp).sub) :=
    decidable_of_iff _ (piece D ρ hp).abelian_iff
  .charge fee (if ha : IsMulCommutative (piece D ρ hp).sub then
    affine D ρ h fee main he r hd hp ha hn (image D ρ).chain M
  else Factors.FirstLayer.direct D ρ hp ha h main he r hd hn M fee)

def localBound (r : Rates) (N fee : ℕ) :=
  fee + max ((workLimit fee r (N^massPower))^61) (Labels.effort r N fee)

def requestBound (r : Rates) (N : ℕ) :=
  max ((callLimit r (N^massPower))^61) (Factors.calls r N)

theorem primitive_trace :
    let Q := primitive D ρ h fee main he r hd hp hn M
    Q.localCost f ≤ localBound r N fee ∧
      (Q.requests f).length ≤ requestBound r N ∧ Compact s (Q.run f) ∧
        (Compatible ρ (entries M) → Checks f Q → Exact (Q.run f) (Matches ρ (entries M))) := by
  dsimp only [primitive]
  split
  · rename_i ha
    have ht := affine_trace D ρ h fee f main he r hd hp ha hn (image D ρ).chain M
    exact ⟨Nat.add_le_add_left (ht.1.trans (le_max_left _ _)) fee,
      ht.2.1.trans (le_max_left _ _),ht.2.2⟩
  rename_i ha
  have ht := Factors.FirstLayer.direct_trace D ρ hp ha h main he r hd hn M fee f
  exact ⟨Nat.add_le_add_left (ht.1.trans (le_max_right _ _)) fee,
    ht.2.1.trans (le_max_right _ _),ht.2.2⟩


end GI.LogSquared.Wide.Series
end
