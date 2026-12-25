module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.LogSquared.DescentRAM.Width

@[expose] public section

/-!
# The exact traversal of a correct affine call

The two relations specify what each individual local instruction must
produce. The proof of a visit then follows the dimension recursion,
including both the presence and absence of a residual call.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3300
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
open GI.LogSquared.Wide

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

variable {α β : Type} {Γ : Formula.Context α}

open GI.Faithful GI.RAM.First.Quartic.Inflation

variable {a : Root}

open Tape

namespace Node

variable (b : Node a)

def Starts (l : Script) (v : Bits) : Prop :=
  (∃ hs, b.M.select b.positive = .inr hs ∧ l = b.log ∧ v = back b.output) ∨
  (∃ C, b.M.select b.positive = .inl C ∧ l = [] ∧
    v = call (Fork.mk b C).upper.input ++ call (Fork.mk b C).keep)

end Node

namespace Fork

variable (t : Fork a)

abbrev top := false :: Labels.pair t.keep t.upper.output

def Continues (v : Bits) : Prop :=
  (t.upper.result.data = none ∧ v = back [false]) ∨
  (∃ h : t.Hit, v = call h.lower.input ++ back h.carry)

abbrev Hit.bottom {t : Fork a} (h : t.Hit) := true :: Labels.pair h.carry h.lower.output

end Fork

def Root.ports (a : Root) : Ports where
  enter u l v := ∃ b : Node a, u = b.input ∧ b.Starts l v
  resume u l v := l = [] ∧
    ((∃ t : Fork a, u = t.top ∧ t.Continues v) ∨
      ∃ (t : Fork a) (h : t.Hit), u = h.bottom ∧
        v = back (Solvable.reply t.b.act h.shifted))

namespace Node

theorem visit (b : Node a) :
    Tape.Visit a.ports a.reserve b.M.dimension b.input b.log b.output := by
  cases sel : b.M.select b.positive with
  | inr hs =>
    exact Tape.Visit.leaf b.positive b.input_bound b.output_bound
      ⟨b,rfl,.inl ⟨hs,sel,rfl,rfl⟩⟩
  | inl C =>
    let t := Fork.mk b C
    have start : a.ports.enter b.input [] (call t.upper.input ++ call t.keep) :=
      ⟨b,rfl,.inr ⟨C,sel,rfl,rfl⟩⟩
    have first := visit t.upper
    cases e : t.upper.result.data with
    | none =>
      obtain ⟨l,v⟩ := t.failed sel e
      change b.log = t.upper.log at l
      rw [l]
      exact Tape.Visit.failed C.upper_lt b.input_bound b.output_bound t.keep_bound start first
        ⟨rfl,.inl ⟨t,rfl,.inl ⟨e,congrArg back v⟩⟩⟩
    | some z =>
      let h : t.Hit := ⟨z,e⟩
      obtain ⟨l,v⟩ := h.success sel
      change b.log = t.upper.log ++ h.lower.log at l
      rw [l]
      exact Tape.Visit.split C.upper_pos C.lower_pos ((Nat.add_comm _ _).trans C.sum_eq)
        b.input_bound b.output_bound t.keep_bound h.carry_bound start first
        ⟨rfl,.inl ⟨t,rfl,.inr ⟨h,rfl⟩⟩⟩ (visit h.lower)
        ⟨rfl,.inr ⟨t,h,rfl,congrArg back v⟩⟩
termination_by b.M.dimension
decreasing_by
  · exact C.upper_lt
  · exact C.lower_lt

end Node

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
end
