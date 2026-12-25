module

public import GIReduce.LogSquared.Coordinates.Ball

@[expose] public section

/-! # Choose an ordered pair moving the residual into the preceding ball -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

namespace Peel
open scoped commutatorElement
open GI.LogSquared.Classical

variable {G : Type} [Group G] [DecidableEq G] (s : List G)

def test (n : ℕ) (g : G) (z : G × G) := decide (g * ⁅z.1,z.2⁆ ∈ ball s n)

def pick (n : ℕ) (g : G) := ((s.product s).find? (test s n g)).getD (1,1)

theorem found (hs : ∀ x, x ∈ s) {n : ℕ} {g : G} (h : g ∈ ball s (n+1)) :
    (s.product s).find? (test s n g) = some (pick s n g) := by
  unfold pick
  cases e : (s.product s).find? (test s n g) with
  | some z => rfl
  | none =>
    obtain ⟨x,y,hxy⟩ := previous s h
    exact (List.find?_eq_none.mp e (x,y) (List.mem_product.mpr ⟨hs _,hs _⟩)
      (decide_eq_true hxy)).elim

def residual (n : ℕ) (g : G) := g * ⁅(pick s n g).1,(pick s n g).2⁆

theorem descend (hs : ∀ x, x ∈ s) {n : ℕ} {g : G} (h : g ∈ ball s (n+1)) :
    residual s n g ∈ ball s n :=
  by
    have he := List.find?_some (found s hs h)
    unfold test at he
    exact of_decide_eq_true he

theorem along (hs : ∀ x, x ∈ s) {n : ℕ} {g : G} (h : g ∈ ball s n) :
    residual s (n-1) g ∈ ball s (n-1) := by
  cases n with
  | zero =>
    have hg : g = 1 := List.mem_singleton.mp h
    exact descend s hs (hg.symm ▸ Sift.stages_one _ _ _ _)
  | succ n => exact descend s hs h

end Peel

end GI.LogSquared.Coordinates.Native
end
