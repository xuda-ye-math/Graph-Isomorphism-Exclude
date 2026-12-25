module

public import Isomorphism.LogSquared.CentralRAM.Commutative
public import Isomorphism.LogSquared.CentralRAM.Adjoint
public import Isomorphism.LogSquared.CentralRAM.Unwind
public import GIMachine.Quartic.Affine.Principal.Issue
public import GIReduce.Bound.LogSquared.Central.Collect

@[expose] public section

/-! # An ordered normal subgroup with the remaining slot allowance -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}

structure Position (u : Leaf j) where
  node : u.M.NormalNode
  fuel : ℕ
  available : u.M.action.slotDegree node.group ≤ fuel

namespace Position
variable (main : GI.CFSG) (r : ℕ) {u : Leaf j} (z : Position u)

abbrev field (u : Leaf j) := u.M.commutant_field u.hs u.hn

def first (u : Leaf j) : Position u :=
  ⟨u.M.initial,u.M.dimension^2,by rw [u.M.dimension_eq]; exact u.M.action.slotDegree_le _⟩

def result := (Central.collect main r u.hs u.hn z.fuel z.node z.available).result

abbrev Test := Step z.node Chief.tablePower r

theorem decreases (t : z.Test r) : u.M.action.slotDegree t.val.next.group < z.fuel := by
  let _ := u.M.dimension_pos_iff.mp u.hn
  exact (t.val.strict (field u) u.hs).trans_le z.available

def child (t : z.Test r) : Position u :=
  ⟨t.val.next,z.fuel-1,Nat.le_sub_one_of_lt (z.decreases r t)⟩

inductive Move (r : ℕ) (z : Position u)
  | finish (y : Exit u.M z.node r)
  | more (A : z.Test r)

abbrev verdict := (findLayer (N := u.M) z.node u.hs u.hn).answer

def dispatch : u.M.LayerDecision z.node → Move r z := by
  let _ := u.M.dimension_pos_iff.mp u.hn
  intro t
  exact match t with
    | .scalar h => .finish (.packed ⟨Packing.finish (field u) h,Nat.zero_le _⟩)
    | .restrict C => .finish (.restrict C)
    | .abelian A => .more (Central.commutative (field u) A)
    | .perfect A => .more (Central.semisimple (field u) u.hs A main)

abbrev chosen := z.dispatch main r z.verdict

def plug (A : z.Test r) : Exit u.M (z.child r A).node r → Exit u.M z.node r := by
  let _ := u.M.dimension_pos_iff.mp u.hn
  intro y
  exact match y with
    | .packed B => .packed ⟨Packing.prepend (field u) u.hs A.val B.val,by
        change A.val.quotient.size + B.val.size ≤ (A.val.slots + B.val.slots) * _
        rw [add_mul]
        exact Nat.add_le_add A.property B.property⟩
    | .restrict C => .restrict C

def resolve : Move r z → Exit u.M z.node r
  | .finish y => y
  | .more A => z.plug r A ((z.child r A).result main r)

theorem unfold_result : z.result main r = z.resolve main r (z.chosen main r) := by
  let _ := u.M.dimension_pos_iff.mp u.hn
  rcases z with ⟨K,k,h⟩
  cases k with
  | zero => exact False.elim ((u.M.action.slotDegree_pos (field u) _).not_ge h)
  | succ k =>
    rw [result]
    dsimp only [chosen,verdict]
    rw [Central.collect]
    dsimp only
    cases (findLayer (N := u.M) K u.hs u.hn).answer <;> try rfl
    all_goals
      simp only [Nat.casesAuxOn, Tally.append, dispatch, resolve, plug, result, child]
      split <;> rename_i e <;> erw [e]

end Position

end GI.LogSquared.CentralRAM
end
