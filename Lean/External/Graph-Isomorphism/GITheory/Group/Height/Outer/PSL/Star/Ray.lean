module

public import GITheory.Group.LinearRoot.Preserve
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section

/-!
# Directions and functionals of elementary root images

A ray gives a nonidentity transvection acting on column vectors.
The configuration records the incidences detected by opposite
row and column families of transvections.
-/

namespace GI.Height.OuterBudget.Star

open Matrix

structure Ray (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  v : V
  f : Module.Dual F V
  v_ne : v ≠ 0
  f_ne : f ≠ 0
  kill : f v = 0

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

structure Configuration (X Y : ι × Fˣ → Ray F V) : Prop where
  xx : ∀ i j, Submodule.span F {(X i).v} = Submodule.span F {(X j).v} ∨
    Submodule.span F {(X i).f} = Submodule.span F {(X j).f}
  yy : ∀ i j, Submodule.span F {(Y i).v} = Submodule.span F {(Y j).v} ∨
    Submodule.span F {(Y i).f} = Submodule.span F {(Y j).f}
  opposite : ∀ i j : ι × Fˣ, i.1 = j.1 → (X i).f (Y j).v ≠ 0 ∧ (Y j).f (X i).v ≠ 0
  cross : ∀ i j : ι × Fˣ, i.1 ≠ j.1 →
    ((X i).f (Y j).v ≠ 0 ∧ (Y j).f (X i).v = 0) ∨
    ((X i).f (Y j).v = 0 ∧ (Y j).f (X i).v ≠ 0)

variable [Fintype ι] [DecidableEq ι]

def Ray.Rep (r : Ray F (ι → F)) (z : ProjectiveSpecialLinearGroup ι F) : Prop :=
  ∃ g : SpecialLinearGroup ι F, LinearRoot.proj _ _ g = z ∧
    ∀ t : ι → F, g • t = t + r.f t • r.v

end GI.Height.OuterBudget.Star
