module

public import GIReduce.Bound.LogSquared.Listed.Walk
public import GIReduce.Bound.Window.Product

@[expose] public section

/-!
# Matching the permutation of the positions

At a full denominator only the outer permutations survive. The
diagonal on the square tests their agreement while the lifted
answer retains both base groups, including their kernels.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)

open GI.Faithful.Window

def free : GeneratorCoset (t.Source × t.Source) :=
  ⟨productGenerators t.left.generators t.right.generators,(t.left.rep,t.right.rep)⟩

theorem free_iff (y : t.Source × t.Source) :
    y ∈ (free t).solutions ↔ y.1 ∈ t.left.solutions ∧ y.2 ∈ t.right.solutions := by
  rw [free,GeneratorCoset.solutions,listGroup_product]
  rfl

abbrev top := Wreath.projection t.J.cover.group (Fin t.q)

def square : t.Source × t.Source →* Equiv.Perm (Fin t.q × Fin t.q) where
  toFun g := Equiv.prodCongr (top t g.1) (top t g.2)
  map_one' := rfl
  map_mul' _ _ := rfl

def positions : t.Source × t.Source →* Perm (t.q*t.q) :=
  finProdFinEquiv.permCongrHom.toMonoidHom.comp (square t)

theorem positions_pair (g : t.Source × t.Source) (i j : Fin t.q) :
    positions t g (finProdFinEquiv (i,j)) =
      finProdFinEquiv (top t g.1 i,top t g.2 j) := by
  change (finProdFinEquiv.permCongr (square t g)) _ = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

abbrev test := Filter.task (free t) (positions t) Window.diagonal

theorem agrees (g : t.Source × t.Source) :
    (test t).Matches (positions t g) ↔ top t g.1 = top t g.2 := by
  constructor
  · intro h
    apply Equiv.ext
    intro i
    have hh := h (finProdFinEquiv (i,i))
    change Window.diagonal _ = Window.diagonal (positions t g _) at hh
    rwa [positions_pair,diagonal_pair,diagonal_pair,decide_eq_true rfl,eq_comm,
      decide_eq_true_eq] at hh
  intro h z
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
  change Window.diagonal _ = Window.diagonal (positions t g _)
  rw [positions_pair,diagonal_pair,diagonal_pair,h]
  simp

def both : t.Source × t.Source →* Perm (t.points+t.points) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (t.faithful.prodMap t.faithful))

theorem injective : Function.Injective (both t) :=
  finSumFinEquiv.permCongrHom.injective.comp
    (Equiv.Perm.sumCongrHom_injective.comp
      (t.faithful_injective.prodMap t.faithful_injective))

end GI.LogSquared.Listed
