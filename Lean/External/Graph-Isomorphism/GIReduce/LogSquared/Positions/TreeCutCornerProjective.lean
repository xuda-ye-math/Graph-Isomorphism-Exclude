module

public import GIReduce.LogSquared.Positions.TreeCutCornerRestrict

@[expose] public section

/-!
# The unit ambiguity of commuting lifts is scalar on every row space
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {J : Type} [DecidableEq J] (b : J → RingFrame F)
variable (s : ∀ i, Pivot (b i)) (i : J)
variable (Y : Type) [AddCommGroup Y] [Module (frameRing b) Y]
variable {G : Type} [Group G]
variable (ρ : G → Y ≃+ Y)
    (hc : ∀ g, ∀ a : frameRing b, ∀ y : Y, ρ g (a • y) = a • ρ g y)
    (hu : ∀ g h, ∃ a : frameRing b, ∀ y, ρ (g*h) y = a • ρ h (ρ g y))
local notation "L₁" => fun g => pinEquiv b s i Y (ρ g) (hc g)

theorem pin_compare (a : frameRing b) (x y : pinSpace b s i Y) (he : x.val = a • y.val) :
    x = ((s i).t ((a i).unop (s i).z)) • y := by
  have hx : pin b s i 1 • x.val = x.val := x.property
  have hy : pin b s i 1 • y.val = y.val := y.property
  apply Subtype.ext
  change x.val = pin b s i ((s i).t ((a i).unop (s i).z)) • y.val
  rw [← compressed_scalar,mul_smul,hy,mul_smul,← he,hx]

include hu in
theorem pin_projective (g h : G) :
    ∃ c : (b i).Eˣ, ∀ x, (L₁) (g*h) x = c.val • (L₁) h ((L₁) g x) := by
  obtain ⟨a,ha⟩ := hu g h
  let r := (s i).t ((a i).unop (s i).z)
  have he (x : pinSpace b s i Y) : (L₁) (g*h) x = r • (L₁) h ((L₁) g x) :=
    pin_compare b s i Y a _ _ (ha x.val)
  by_cases hr : r = 0
  · refine ⟨1,fun x => ?_⟩
    have hx : x = 0 := ((L₁) (g*h)).injective (by rw [he,hr,zero_smul,map_zero])
    rw [hx,map_zero,map_zero,map_zero,smul_zero]
  exact ⟨Units.mk0 r hr,he⟩

def pinProjective : ProjectiveRight (b i).E G (pinSpace b s i Y) where
  act := L₁
  act_mul := pin_projective b s i Y ρ hc hu

end Cut

end Mixed
end GI.LogSquared.Positions
end

