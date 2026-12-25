module

public import GIReduce.Auxiliary.SingleExponential.Components.Movement
public import GIReduce.Auxiliary.SingleExponential.Recursion.Frame
public import GIReduce.Algebra.Finite.Transport.Result
public import GIReduce.Table.Entries

@[expose] public section

/-!
# Restoring the rectangular table

The stabilizer answer is in the original letter numbering. Only the
representative receives the chosen movement. No endpoint generator
or unsuccessful entry is identified with a successful one.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W]

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch GI.Auxiliary.Normalization

variable {P R : Family F G W}

namespace Orbit

variable {o : Orbit P R} {i j : o.Index} {x y : W}

namespace Movement

variable (a : o.Movement i j)

def restoreAnswer [Finite G] (r : Output (a.localSet x y)) : Output (o.table x y i j) where
  answer := Result.shift (o.K i).subtype a.z r.answer
  exact := by
    rw [Result.shift_exact,r.exact]
    exact a.restore x y
  short := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [List.length_map]
    exact (r.short _ ht).trans (Subgroup.card_le_card_group _)

end Movement

variable (o : Orbit P R) (x y : W)

abbrev Cells := ∀ i j, Output (o.table x y i j)

def collect [Finite G] (a : ∀ i j, o.Movement i j)
    (r : ∀ i j, Output ((a i j).localSet x y)) : o.Cells x y :=
  fun i j => (a i j).restoreAnswer (r i j)

variable (r : o.Cells x y)

theorem entries_eq :
    Tables.entries (fun i j => (r i j).answer) = o.table x y :=
  funext fun i => funext fun j => (r i j).exact

def input : Tables.Input G where
  rows := o.count
  action := o.action
  cell i j := (r i j).answer
  compatible := (o.entries_eq x y r).symm ▸ o.compatible x y

theorem input_eq : (o.input x y r).solutions = o.joint x y := by
  change Matches o.action (Tables.entries (fun i j => (r i j).answer)) = _
  rw [o.entries_eq]
  rfl

theorem solved {s : ℕ} {b : Tables.Answer G} (hb : (o.input x y r).Good s b) :
    answers b = o.joint x y := hb.1.trans (o.input_eq x y r)

end Orbit
end GI.Auxiliary.SingleExponential.Components
