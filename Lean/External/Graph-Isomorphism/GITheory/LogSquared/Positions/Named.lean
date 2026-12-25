module

public import GITheory.LogSquared.Positions.Caps
public import GITheory.LogSquared.Positions.Marks

@[expose] public section

/-!
# A common group acting at named positions over possibly different fields
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

structure Named (G I : Type) [Group G] where
  E : I → Type
  V : I → Type
  [field : ∀ i, Field (E i)]
  [add : ∀ i, AddCommGroup (V i)]
  [module : ∀ i, Module (E i) (V i)]
  [dim : ∀ i, FiniteDimensional (E i) (V i)]
  action : ∀ i, LinearRight (E i) G (V i)

attribute [instance] Named.field Named.add Named.module Named.dim

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

abbrev covectors (i : I) := Dual (A.E i) (A.V i)
abbrev Vectors := Σ i, A.V i
abbrev Forms := Σ i, A.covectors i

/-- Sort the marks into the two variances, keeping their position tags. -/
abbrev Frame := List A.Vectors × List A.Forms

def length (x : A.Frame) := x.1.length + x.2.length
abbrev primal (x : A.Frame) := Marks.space A.E x.1
abbrev dual (x : A.Frame) := Marks.space A.E x.2

def test (x : A.Frame) : Subgroup G :=
  ⨅ i, Movement.tested (A.action i) (A.primal x i) (A.dual x i)

def row (x : A.Frame) : Subgroup G :=
  ⨅ i, Movement.pointwise (A.action i) (A.primal x i) ⊓
    Movement.pointwise (Movement.dual (A.action i)) (A.dual x i)

variable [Fintype I]

def movement (Y : Subgroup G) := ∑ i, Movement.amount (A.action i) Y

theorem movement_mono {H Y : Subgroup G} (h : H ≤ Y) : A.movement H ≤ A.movement Y :=
  Finset.sum_le_sum fun i _ => Movement.mono (A.action i) H h

theorem movement_le {x : A.Frame} {Y : Subgroup G} (h : Y ≤ A.test x) :
    A.movement Y ≤ A.length x := by
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Movement.bound (A.action i) Y (U := A.primal x i) (B := A.dual x i)
      (h.trans (iInf_le _ i))) ?_
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (Marks.budget (E := A.E) x.1) (Marks.budget (E := A.E) x.2)

end Named

end GI.LogSquared.Positions
end

