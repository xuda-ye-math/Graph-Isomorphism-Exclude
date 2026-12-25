module

public import GIReduce.LogSquared.Positions.TreeDualFlagTrack

@[expose] public section

/-! # One diagonalization increases the head unless it is full -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Module Function
open scoped _root_.Classical
namespace Flag
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
open Submodule
variable {σ : G →* (V ≃ₗ[F] V)} {p : ℕ} [Fact p.Prime] [CharP F p]

namespace Track
variable (d : Track σ p) {Y C : Submodule F V} (y : d.Accept Y)
    (hc : IsCompl (d.A ⊔ Y) C)

def advance (y : d.Accept Y) (hc : IsCompl (d.A ⊔ Y) C) : Track σ p where
  act := split d.act hc (stable_add y)
  A := d.A ⊔ Y
  stable := keeps hc _ (stable_add y) le_rfl
  clear := add_clear y hc
  tail := ⟨C,hc,right _ _ _⟩
  factors := d.factors.trans (Flag.factors _ _ _)
  primary x hx := by
    have e := Flag.primary d.act hc (stable_add y) (p := p) x hx
    obtain ⟨k,hk⟩ := d.primary _ e
    refine ⟨1+k,?_⟩
    rw [pow_add,pow_one,pow_mul]
    exact hk

theorem grows (h : d.A ≠ ⊤) : d.A < (d.advance y hc).A :=
  (y.resolve_right fun k => h k.1).grows

theorem persists (h : d.A = ⊤) : (d.advance y hc).A = ⊤ :=
  top_unique (h ▸ (show d.A ≤ (d.advance y hc).A from le_sup_left))

end Track

end Flag
end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
