module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Colors
public import GIReduce.Auxiliary.SingleExponential.Components.Nonfull
public import GIMachine.Auxiliary.SingleExponential.Components.Service

@[expose] public section

/-!
# Asking the small-table service for a color comparison

The cover action is transitive. Fullness is therefore equivalent to
agreement of every pair of colors. In the remaining case, the exact
table answer is already a non-full restriction on the original labels.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.ColorRAM

open GI.Auxiliary.SingleExponential.Components GI.Auxiliary.SingleExponential.Components.Covering
open GI.Faithful

variable {G : Type} [Group G] [DecidableEq G] {s : ℕ} (π : G →* Perm s)
    (hi : Function.Injective π) (l : List G) (hl : listGroup l = ⊤)
    (D : Deck G) (x y : D.Index → ℕ)

def problem : SmallTable.Problem where
  G := G
  s := s
  u := π
  faithful := hi
  gens := l
  top := hl
  t := D.colors x y
  bound := D.short x y π hi

omit [DecidableEq G] in
theorem full_iff : (D.colors x y).solutions = Set.univ ↔ ∀ i j, x i = y j := by
  rw [D.solutions]
  constructor
  · intro h i j
    obtain ⟨g,rfl⟩ := D.trans i j
    have e : g ∈ {g | ∀ a, y (D.action.act a g) = x a} := h.symm ▸ Set.mem_univ _
    exact (e i).symm
  · exact fun h => Set.eq_univ_of_forall fun _ i => (h i _).symm

def restrict (S : SmallTable.Solver) (h : (D.colors x y).solutions ≠ Set.univ) :
    Nonfull (D.colors x y).solutions where
  answer := S.run (problem π hi l hl D x y)
  contains := (S.good (problem π hi l hl D x y)).1.symm.subset
  proper := fun e => h ((S.good (problem π hi l hl D x y)).1.symm.trans e)

end GI.RAM.Auxiliary.SingleExponential.Components.ColorRAM
