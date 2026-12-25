module

public import GIReduce.LogSquared.Positions.ChartBasis

@[expose] public section

/-!
# The complete row schedule, including the empty frame and no extra heavy lock
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] vectorEq heavyVectors formEq forms
variable [DecidableEq X]

def marks (r : ℕ) : List ((globalHeavy D).Frame × Option (Heavy A w u)) :=
  ((roster D (Main D).subtype (main_names D)).frames (4*r)) ×ˢ lockOrder D

theorem marks_iff (r : ℕ) (v : (globalHeavy D).Frame) (i : Option (Heavy A w u)) :
    (v,i) ∈ marks D r ↔ (globalHeavy D).length v ≤ 4*r := by
  simp only [marks,List.mem_product,Named.Catalogue.frames_iff,lock_full,and_true]

theorem marks_count {r : ℕ} (h : LinearLayout A w u r p) :
    (marks D r).length ≤ 2^(14*r^2) := by
  have hn : Fintype.card (Heavy A w u) ≤ 2^r :=
    (Fintype.card_subtype_le _).trans (h.slots.trans ((Nat.le_add_right u 2).trans
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) h.cutoff))))
  have hr := h.width
  have ho : Fintype.card (Heavy A w u)+1 ≤ 2^(r+1) := by
    rw [pow_succ]
    have := Nat.pow_pos (n := r) (by decide : 0 < 2)
    omega
  rw [marks,List.length_product,lock_length]
  let _ : ∀ i, Finite ((heavy D (Main D).subtype (main_names D)).E i) :=
    fun i => (heavy_finite D (Main D).subtype (main_names D) i).finite
  refine (Nat.mul_le_mul (Named.Catalogue.size (roster D (Main D).subtype (main_names D))
    (width D (Main D).subtype (main_names D) h) hn _) ho).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

end Chart

end Mixed
end GI.LogSquared.Positions
end

