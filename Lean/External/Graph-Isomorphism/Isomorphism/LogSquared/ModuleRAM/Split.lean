module

public import Isomorphism.LogSquared.ModuleRAM.Action

@[expose] public section

/-! # Simple modules and proper invariant subspaces, including the zero case -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ModuleTest

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open scoped _root_.Classical

namespace Action

variable (x : Action)

/-- The empty vector space has no proper nonzero cut. A separate tag
distinguishes it from a nonzero simple representation. -/
def answer :=
  if h : x.frame.dimension = 0 then [false]
  else true :: Affine.decision x.frame (x.frame.select (Nat.pos_of_ne_zero h))

def cutWord (r : List x.V) := true :: true :: Elimination.rows x.coords.tests r

def Valid (w : Bits) : Prop :=
  (w = [false] ∧ Subsingleton x.V) ∨
  (w = [true,false] ∧ Nontrivial x.V ∧ x.linear.Simple) ∨
  ∃ rows : List x.V, w = x.cutWord rows ∧
    rows.length ≤ max x.coords.gens.length x.coords.tests.length ∧
    x.linear.Stable (rowSpan (ZMod x.p) rows) ∧
    rowSpan (ZMod x.p) rows ≠ ⊥ ∧ rowSpan (ZMod x.p) rows ≠ ⊤

theorem correct : x.Valid x.answer := by
  unfold answer
  split
  next h =>
    exact Or.inl ⟨rfl,not_nontrivial_iff_subsingleton.mp
      (fun n => h.not_gt (x.frame.dimension_pos_iff.mpr n))⟩
  next h =>
    have pos := Nat.pos_of_ne_zero h
    right
    cases x.frame.select pos with
    | inr hs => exact Or.inl ⟨rfl,x.frame.dimension_pos_iff.mp pos,hs.down⟩
    | inl C => exact Or.inr ⟨C.rows,rfl,C.short,C.stable,C.nonzero,C.proper⟩

theorem measured : CoreRAM.Polynomial input answer := by
  apply CoreRAM.polynomial
  intro α Γ e w
  have z := Affine.Data.read (M := fun i => (e i).frame) (u := fun i => (e i).blank)
    (x := fun i => Affine.Principal.zeroJob (e i).frame) w
  apply cases_word (bit_isZero z.dimension)
  · apply (Word.bit _ false).congr
    intro i
    rw [answer,dite_eq_left i.2]
  let f := @Subtype.val α (fun i => ¬ (e i).frame.dimension = 0)
  have pos := fun i => Nat.pos_of_ne_zero (show (e (f i)).frame.dimension ≠ 0 from i.2)
  have h := (z.reindex f).select Nonunit.twisted pos
  apply ((Word.bit _ true).append h).congr
  intro i
  rw [answer,dite_eq_right i.2]
  rfl

/-- A single exponent covers every prime (in unary), dimension, generating
list and finite acting group. There is no promise on the characteristic. -/
theorem uniform :
    ∃ (p : RAM.Program) (b : ℕ), ∀ x : Action, ∃ w : Bits, x.Valid w ∧
      RunsIn p x.input w ((x.input.length+2)^b) := by
  obtain ⟨p,b,h⟩ := measured
  exact ⟨p,b,fun x => ⟨_,x.correct,h x⟩⟩

end Action

end GI.LogSquared.ModuleTest
end
