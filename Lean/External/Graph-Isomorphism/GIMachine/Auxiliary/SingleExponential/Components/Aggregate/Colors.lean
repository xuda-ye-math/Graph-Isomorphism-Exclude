module

public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Plan
public import GIMachine.Auxiliary.SingleExponential.Components.Covering.Colors

@[expose] public section

/-!
# Restoring the aggregate dimension test

The exact color answer on cover rows contains every label of a
physical comparison. A non-full answer is therefore a valid cut
for the original two-sided problem.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Covering Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {V : Submodule F W}
    {x y : W} {d : Hand} {o : Orbit P R} {a : o.Index} {D : Deck G}

open GI.RAM.Auxiliary.SingleExponential.Components

def ranks (d : Hand) (o : Orbit P R) (a : o.Index) (D : Deck G) (x : W)
    (i : D.Index) := finrank F (ideal d o a D x i)

namespace Cluster

variable (u : Cluster V x y d o a D)

variable [Module.Finite F W]

theorem colors_eq :
    (D.colors (ranks d o a D x) (ranks d o a D y)).solutions = u.pattern.colors :=
  D.solutions _ _

variable [DecidableEq G] {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (hi : Function.Injective π)
    (l : List G) (hl : listGroup l = ⊤) (S : GI.RAM.Auxiliary.SingleExponential.SmallTable.Solver)

omit [DecidableEq G] in
theorem nonfull (h : u.pattern.colors ≠ Set.univ) :
    (D.colors (ranks d o a D x) (ranks d o a D y)).solutions ≠ Set.univ :=
  fun t => h (u.colors_eq.symm.trans t)

def cut (h : u.pattern.colors ≠ Set.univ) : Nonfull (solutions P R x y) :=
  (ColorRAM.restrict π hi l hl D _ _ S (u.nonfull h)).weaken
    (u.colors.trans u.colors_eq.symm.subset)

end Cluster

end GI.Auxiliary.SingleExponential.Components.Aggregate
