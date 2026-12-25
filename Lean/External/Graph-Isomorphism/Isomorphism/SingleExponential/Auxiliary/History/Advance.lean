module

public import Isomorphism.SingleExponential.Auxiliary.History.Round

@[expose] public section

/-!
# One step and the final reading of a finite restoration replay
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Equation

open GI.Auxiliary.SingleExponential.History

variable (k : Equation)

abbrev attempt (x : k.Current) := GI.Auxiliary.SingleExponential.History.attempt k.d x
abbrev move (s : k.State) := advance k.d s
abbrev final (s : k.State) := result k.d s
abbrev last (x : k.Current) := (k.move)^[k.t] (false,x)
abbrev restore (x : k.Current) := (x.2.solve k.d).answer

theorem miss (x : k.Current) (b : k.Bad) (h : (k.cut x.2).solve = .inl b) :
    k.attempt x = .inl b := by
  unfold attempt GI.Auxiliary.SingleExponential.History.attempt
  rw [k.step_bad _ _ h]
  rfl

theorem hit (x : k.Current) (v : (k.cut x.2).Pair) (h : (k.cut x.2).solve = .inr v) :
    k.attempt x = .inr ⟨_,x.2.combine v.1 v.2⟩ := by
  unfold attempt GI.Auxiliary.SingleExponential.History.attempt
  rw [k.step_good _ _ h]
  rfl

theorem freeze (s : k.State) (e : s.1 = true) : k.move s = s := ite_eq_left e

theorem stop (s : k.State) (e : s.1 ≠ true) (b : k.Bad) (h : k.attempt s.2 = .inl b) :
    k.move s = (true,s.2) := by
  unfold move advance
  rw [ite_eq_right e,show GI.Auxiliary.SingleExponential.History.attempt k.d s.2 = _ from h]

theorem next (s : k.State) (e : s.1 ≠ true) (y : k.Current) (h : k.attempt s.2 = .inr y) :
    k.move s = (false,y) := by
  unfold move advance
  rw [ite_eq_right e,show GI.Auxiliary.SingleExponential.History.attempt k.d s.2 = _ from h]

theorem restore_eq (x : k.Current) :
    k.final (k.last x) = (k.restore x).map id dropBound :=
  solve k.d x.2

theorem restore_bad (x : k.Current) (b : k.Bad) (h : k.final (k.last x) = .inl b) :
    k.restore x = .inl b := by
  rw [k.restore_eq] at h
  cases he : k.restore x with
  | inl a =>
    rw [he] at h
    exact congrArg Sum.inl (Sum.inl.inj h)
  | inr a => rw [he] at h; contradiction

theorem restore_good (x y : k.Current) (h : k.final (k.last x) = .inr y) :
    ∃ a, k.restore x = .inr a ∧ dropBound a = y := by
  rw [k.restore_eq] at h
  cases he : k.restore x with
  | inl a => rw [he] at h; contradiction
  | inr a =>
    rw [he] at h
    exact ⟨a,rfl,Sum.inr.inj h⟩

end Equation

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
