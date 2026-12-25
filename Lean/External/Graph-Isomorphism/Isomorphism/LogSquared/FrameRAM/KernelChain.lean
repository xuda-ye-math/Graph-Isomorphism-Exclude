module

public import Isomorphism.LogSquared.FrameRAM.KernelTest

@[expose] public section

/-! # Intersect an ordered family of small-index conditions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Subgroup
namespace SmallMeet
open scoped _root_.Classical
variable {G : Type} [Group G]

variable {m : ℕ} (K : Fin m → Subgroup G) (s : List G) (b : ℕ)

def chain : ℕ → List G
  | 0 => s
  | j+1 => if h : j < m then restrict (chain j) (K ⟨j,h⟩) b else chain j

theorem next (j : Fin m) :
    chain K s b (j.val+1) = restrict (chain K s b j.val) (K j) b := by
  rw [chain,dite_eq_left j.isLt]

theorem space {n : ℕ} (u : G →* Perm n) (hf : Function.Injective u) (k : ℕ) :
    (chain K s b k).length ≤ s.length+n*n := by
  induction k with
  | zero => exact Nat.le_add_right _ _
  | succ k ih =>
    rw [chain]
    split
    · exact (length _ _ _ u hf).trans (Nat.le_add_left _ _)
    exact ih

theorem mem [Finite G] (hk : ∀ j, (K j).index ≤ b) (g : G) (k : ℕ) (h : k ≤ m) :
    g ∈ listGroup (chain K s b k) ↔ g ∈ listGroup s ∧ ∀ j : Fin m, j.val < k → g ∈ K j := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain,dite_eq_left (show k < m from h),correct _ _ _ (hk _),mem_inf,ih (by omega)]
    constructor
    · rintro ⟨last,start,prev⟩
      refine ⟨start,fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl | rfl
      · exact prev j hl
      exact last
    · rintro ⟨start,all⟩
      exact ⟨all ⟨k,h⟩ (Nat.lt_succ_self k),start,fun j hj => all j (by omega)⟩

theorem all [Finite G] (hk : ∀ j, (K j).index ≤ b) (g : G) :
    g ∈ listGroup (chain K s b m) ↔ g ∈ listGroup s ∧ ∀ j, g ∈ K j := by
  rw [mem _ _ _ hk _ _ le_rfl]
  exact and_congr_right fun _ => ⟨fun f j => f j j.isLt,fun f j _ => f j⟩

end SmallMeet

end GI.LogSquared.FrameRAM
end
