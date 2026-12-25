module

public import GITheory.LogSquared.Polar.Lift

@[expose] public section

/-!
# From Levi conjugation to additive parameter amplification
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]

def Covariant (u : Shears F G l) (L : SL(l,F) → G) : Prop :=
  ∀ g X, L g * u.act X = u.act (g.val * X * adj σ g.val) * L g

namespace Shears

def restrict (u : Shears F G l) (D : Block F l k) : Shears F G k where
  act X := u.act (insertAt σ D.put X)
  add X Y := by rw [map_add,u.add]

end Shears

variable {σ} {u : Shears F G l} {L : SL(l,F) → G}
    (hc : Covariant σ u L) (D : Block F l k)
    {H : Subgroup G} (h : ∀ g : SL(k,F), L (extend D g) ∈ H)

include hc h in
theorem congruences : Stable ((u.restrict σ D).permitted H) σ.toRingHom := by
  intro X hx p i hp s
  let g := SpecialLinearGroup.transvection hp s
  let v := u.restrict σ D
  have hl := h g
  have he : L (extend D g) * v.act X = v.act (g.val * X * adj σ g.val) * L (extend D g) := by
    change _ * u.act (insertAt σ D.put X) = u.act (insertAt σ D.put _) * _
    rw [scale_congr,hc]
  have ha := H.mul_mem hl (show v.act X ∈ H from hx)
  rw [he] at ha
  have hb := (H.mul_mem_cancel_right hl).mp ha
  change v.act (changeBy p i s (σ s) X) ∈ H
  rw [changeBy,v.sub,← adj_elementary σ p i s]
  exact H.mul_mem (H.inv_mem hx) hb

include hc h in
theorem amplified [Finite F] [Finite G] (hk : 4 ≤ k)
    (ht : H.index < Nat.card F^(k.choose 2)) (x : Triangle F k) :
    u.act (insertAt σ D.put (strict x)) ∈ H :=
  (u.restrict σ D).amplify H (congruences hc D h) hk ht x

end GI.LogSquared.Polar
