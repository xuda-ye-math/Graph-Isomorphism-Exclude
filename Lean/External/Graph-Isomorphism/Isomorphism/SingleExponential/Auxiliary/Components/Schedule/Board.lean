module

public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Cases
public import Isomorphism.SingleExponential.Auxiliary.Components.Grid

@[expose] public section

/-!
# Interpreting the shifted board

The raw answer of a movement task is on a subgroup. Postmultiply
by the displayed offset after embedding its generators. The solved
table constrains every row at once and is a proper restriction.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport GI.Auxiliary.Normalization

variable {p m c : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]

namespace Board

variable {q : Comparison p G X W} (b : Board q)

abbrev Packet (k : b.Index × b.Index) := Output (b.datum k.1 k.2).B.goal
abbrev Raw := ∀ k : Fin (b.n * b.n), b.Packet (b.position k)

variable (r : b.Raw)

abbrev atCell (i j : b.Index) := Grid.unpack (A := b.Packet) r i j

def cell (i j : b.Index) : Output (b.T i j) where
  answer := Result.shift (b.datum i j).K.subtype (b.offset i j) (b.atCell r i j).answer
  exact := by
    rw [Result.shift_exact,(b.atCell r i j).exact]
    exact b.exact i j
  short := by
    let : Finite G := Finite.of_injective _ q.inj
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [List.length_map]
    exact ((b.atCell r i j).short _ ht).trans (Subgroup.card_le_card_group _)

theorem cells : Tables.entries (fun i j => (b.cell r i j).answer) = b.T :=
  funext fun i => funext fun j => (b.cell r i j).exact

def input : Tables.Input G where
  rows := b.n
  action := b.action
  cell i j := (b.cell r i j).answer
  compatible := (b.cells r).symm ▸ b.valid

theorem solutions : (b.input r).solutions = Matches b.action b.T := by
  change Matches b.action (Tables.entries (fun i j => (b.cell r i j).answer)) = _
  rw [b.cells]

variable [DecidableEq G]

def problem : SmallTable.Problem where
  G := G
  s := Fintype.card X
  u := q.u
  faithful := q.faithful
  gens := q.gens
  top := q.top
  t := b.input r
  bound := by
    intro i j v hv
    let D : Data q.π := ⟨q.D,q.inj⟩
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    calc
      _ ≤ (Fintype.card X).factorial := ((b.cell r i j).short v hv).trans D.order
      _ ≤ (Fintype.card X) ^ (Fintype.card X) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (Fintype.card X)) ^ (Fintype.card X) :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((Fintype.card X)^2) := by rw [← pow_mul,pow_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.le_succ _) _)

def finish (S : SmallTable.Solver) (r : b.Raw) : Nonfull q.goal where
  answer := S.run (b.problem r)
  contains := b.keep.trans ((S.good (b.problem r)).1.trans (b.solutions r)).symm.subset
  proper := fun e => b.proper (((S.good (b.problem r)).1.trans (b.solutions r)).symm.trans e)

end Board

end GI.RAM.Auxiliary.SingleExponential.Components
