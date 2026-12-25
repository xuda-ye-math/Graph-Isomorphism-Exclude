module

public import Isomorphism.LogSquared.RawRAM.Turn

@[expose] public section

/-! # Recovering all raw requests in chronological order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.Large.Linear GI.Faithful.Layer
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Section Cursor)
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open GI.LogSquared.Affine.Raw (pairs)
namespace SeriesRun

structure Run where
  x : StageInput
  z : x.sample.t.Pairs
  f : Replies x.F x.hd
  s : Item x.F x.hd → Script

namespace Run

variable (r : Run)

def count := r.x.j.degree ^ 2
def level (i : ℕ) := (Cursor.root r.x).seek (r.count - i)
def stage (i : ℕ) := walk (r.level i) r.z
def trace (i : ℕ) := (r.stage i).requests r.f
def state (i : ℕ) := (r.stage i).run r.f
def word (i : ℕ) := r.x.sample.pairs (r.state i)
def action (i : ℕ) := leg (r.level (i+1)) (r.state i)
def issued (i : ℕ) := (r.action i).requests r.f
def script (i : Fin r.count) := (r.issued i.val).flatMap r.s
def root := pairs r.x.F r.x.hd r.z

theorem initial : r.trace 0 = [] ∧ r.state 0 = r.z :=
  exhausted (Cursor.root r.x) r.z r.f r.count (Cursor.root r.x).limit

theorem last : r.stage r.count = r.root := by
  rw [stage,level,Nat.sub_self]
  rfl

theorem next_level (i : ℕ) (hi : i < r.count) : (r.level (i+1)).next = r.level i := by
  unfold level
  rw [show r.count - i = (r.count - (i+1)) + 1 by omega,Cursor.succ]

theorem step (i : ℕ) (hi : i < r.count) :
    r.trace (i+1) = r.trace i ++ r.issued i ∧ r.state (i+1) = (r.action i).run r.f := by
  have h := decompose (r.level (i+1)) r.z r.f
  rw [r.next_level i hi] at h
  exact h

theorem history (k : ℕ) (hk : k ≤ r.count) :
    (r.trace k).flatMap r.s = ((List.finRange r.count).take k).flatMap r.script := by
  induction k with
  | zero => rw [r.initial.1,List.take_zero]; rfl
  | succ k ih =>
    have lt : k < (List.finRange r.count).length := by simpa using hk
    rw [(r.step k hk).1,List.flatMap_append,List.take_succ_eq_append_getElem lt,
      List.flatMap_append,List.flatMap_singleton,ih (by omega),List.getElem_finRange]
    rfl

theorem complete :
    (List.finRange r.count).flatMap r.script = (r.root.requests r.f).flatMap r.s := by
  have h := r.history r.count le_rfl
  rw [List.take_of_length_le (by simp),trace,r.last] at h
  exact h.symm

end Run

end SeriesRun

end GI.LogSquared.Feedback.RawPlay
end
