module

public import GITheory.Group.Height.Outer.PSL.Basis.Axes

@[expose] public section

/-!
# Simultaneous normalization of the opposite stars

The same basis works for every nonzero coefficient on every axis.
Swapping the families is the only orientation choice.
-/

namespace GI.Height.OuterBudget.Star

variable {F : Type*} [Field F] {n : ℕ}

def Normal (X Y : Fin (n+2) × Fˣ → Ray F (Fin (n+3) → F)) : Prop :=
  ∃ B : Module.Basis (Fin (n+3)) F (Fin (n+3) → F),
    ∀ (i : Fin (n+2)) (a : Fˣ), ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧
      (∀ t, (X (i,a)).f t • (X (i,a)).v = (c * B.repr t 0) • B i.succ) ∧
      (∀ t, (Y (i,a)).f t • (Y (i,a)).v = (d * B.repr t i.succ) • B 0)

variable {X Y : Fin (n+2) × Fˣ → Ray F (Fin (n+3) → F)}

theorem Oriented.normal (h : Oriented X Y) : Normal X Y := by
  obtain ⟨B,hB⟩ := diagonal_basis (axis X Y) (test X Y) h.diagonal
  have hd (i j : Fin (n+3)) : test X Y i (B j) = 0 ↔ i ≠ j :=
    hB j ▸ h.diagonal i j
  refine ⟨B,?_⟩
  intro i a
  obtain ⟨c,hc,ex⟩ := (X (i,a)).axis_action B (test X Y) hd i.succ 0
    (h.x_axis i a) (fun k hk => hB k ▸ h.x_test i a k hk)
  obtain ⟨d,hd,ey⟩ := (Y (i,a)).axis_action B (test X Y) hd 0 i.succ
    (h.y_axis i a) (fun k hk => hB k ▸ h.y_test i a k hk)
  exact ⟨c,d,hc,hd,ex,ey⟩

theorem Configuration.normal (h : Configuration X Y) : Normal X Y ∨ Normal Y X :=
  h.oriented.imp Oriented.normal Oriented.normal

end GI.Height.OuterBudget.Star
