module

public import Isomorphism.LogSquared.RawRAM.Step
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Turn

@[expose] public section

/-! # One reverse traversal of the abelian series -/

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

open scoped List
variable {x : StageInput}

def walk (q : Cursor x) (z : x.sample.t.Pairs) :=
  GI.LogSquared.Affine.Raw.walk x.F.leftover_inside z q.above q.series

def leg : Cursor x → x.sample.t.Pairs → GI.LogSquared.Affine.Raw.TasksAt x.F x.hd x.sample.t.Pairs
  | ⟨_,_,.done _⟩,y => .done y
  | ⟨_,hb,.next w _v _⟩,y =>
    GI.LogSquared.Affine.Raw.send (v := _v) hb (w.small.trans x.F.leftover_inside) y

variable (q : Cursor x) (z : x.sample.t.Pairs) (f : Replies x.F x.hd)

theorem skip (h : q.ended) : leg q z = .done z := by
  rcases q with ⟨B,hb,p⟩
  cases p with
  | done => rfl
  | next w => exact (w.strict.not_ge (w.small.trans h)).elim

theorem active (h : ¬q.ended) : send (q.active h) z = leg q z := by
  rcases q with ⟨B,hb,p⟩
  cases p with
  | done he => exact (h he.ge).elim
  | next => rfl

theorem decompose :
    let y := (walk q.next z).run f
    (walk q z).requests f = (walk q.next z).requests f ++ (leg q y).requests f ∧
    (walk q z).run f = (leg q y).run f := by
  rcases q with ⟨B,hb,p⟩
  cases p with
  | done => exact ⟨rfl,rfl⟩
  | next w v tail =>
    simp only [walk,GI.LogSquared.Affine.Raw.walk,Query.requests,Query.run,
      Query.requests_bind,Query.run_bind]
    exact ⟨rfl,rfl⟩

theorem initial_segment (n : ℕ) : (walk (q.seek n) z).requests f <+: (walk q z).requests f := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    rw [Cursor.succ]
    exact List.IsPrefix.trans ⟨_, (decompose (q.seek n) z f).1.symm⟩ ih

theorem exhausted (n : ℕ) (hn : q.series.rounds ≤ n) :
    (walk (q.seek n) z).requests f = [] ∧ (walk (q.seek n) z).run f = z := by
  induction n generalizing q with
  | zero =>
    rcases q with ⟨B,hb,p⟩
    cases p with
    | done => exact ⟨rfl,rfl⟩
    | next => simp [Series.rounds] at hn
  | succ n ih =>
    rw [Cursor.seek,Function.iterate_succ_apply]
    rcases q with ⟨B,hb,p⟩
    cases p with
    | done =>
      rw [Function.iterate_fixed (by rfl)]
      exact ⟨rfl,rfl⟩
    | next w v p =>
      exact ih ⟨w.upper,hb.trans w.strict.le,p⟩ (Nat.le_of_succ_le_succ hn)

end GI.LogSquared.Feedback.RawPlay
end
