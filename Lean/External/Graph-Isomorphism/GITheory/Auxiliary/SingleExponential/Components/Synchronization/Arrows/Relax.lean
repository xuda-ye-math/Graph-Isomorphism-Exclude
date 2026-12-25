module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Radical

@[expose] public section

/-!
# Relaxations at one level of the cover

The child labels and all their chosen transporters stay fixed. In the radical
case the new tests preserve left ideals. In the semisimple case they commute
with small spaces of operators transported by the child action. In both cases
passing the original leaves implies passing the relaxed leaves.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}

/-- A family of operator spaces. We count dimensions over the prime field
after multiplying the local width bound by the degree of the center. -/
structure Pencils (A : Demand P R x y d) (s : ℕ) where
  T : ∀ z, Submodule F (Corner (A.c z))
  one : ∀ z, 1 ∈ T z
  nonscalar : ∀ z, ∃ t ∈ T z, t ∉ Subalgebra.center F (Corner (A.c z))
  scalar : ∀ z r, r ∈ Subalgebra.center F (Corner (A.c z)) → ∀ t ∈ T z, r * t ∈ T z
  comm : ∀ z t, t ∈ T z → ∀ a ∈ A.rules.K z, t * a = a * t
  stable : ∀ z g t, t ∈ T (A.action.act z g) ↔ stepEquiv A.rules z g t ∈ T z
  width : ∀ z, finrank F (T z) ≤
    finrank F (Subalgebra.center F (Corner (A.c z))) * 2 ^ (8005 * s + 1)

variable {A : Demand P R x y d}

namespace Pencils

variable (B : Pencils A s)

/-- The leaf test algebra is the centralizer of the local operators. -/
def centralizer (z : A.Index) : Subalgebra F (Corner (A.c z)) :=
  Subalgebra.centralizer F (B.T z : Set (Corner (A.c z)))

theorem proper (z : A.Index) : B.centralizer z ≠ ⊤ := by
  intro h
  obtain ⟨t, ht, hs⟩ := B.nonscalar z
  refine hs (Subalgebra.mem_center_iff.mpr fun a => ?_)
  have ha : a ∈ B.centralizer z := h.ge Algebra.mem_top
  exact ((Subalgebra.mem_centralizer_iff F).mp ha t ht).symm

theorem normal (z : A.Index) (g : G) (x : Corner (A.c (A.action.act z g))) :
    x ∈ B.centralizer (A.action.act z g) ↔ stepEquiv A.rules z g x ∈ B.centralizer z := by
  let e := stepEquiv A.rules z g
  constructor
  · intro hx t ht
    obtain ⟨u, rfl⟩ := e.surjective t
    have h := (Subalgebra.mem_centralizer_iff F).mp hx u ((B.stable z g u).mpr ht)
    exact (map_mul e u x).symm.trans ((congrArg e h).trans (map_mul e x u))
  · intro hx t ht
    apply e.injective
    rw [map_mul, map_mul]
    exact (Subalgebra.mem_centralizer_iff F).mp hx _ ((B.stable z g t).mp ht)

end Pencils

/-- The two kinds of relaxed comparisons share their original witnesses. -/
inductive Relaxation (A : Demand P R x y d) (s : ℕ)
  | radical (nonzero : Ring.jacobson (A.rules.K A.first) ≠ ⊥)
      (proper : ∀ z, radicalAlgebra (A.rules.K z) ≠ ⊤)
  | pencil (B : Pencils A s)

namespace Relaxation

variable (v : Relaxation A s)

def K (z : A.Index) : Subalgebra F (Corner (A.c z)) :=
  match v with
  | .radical _ _ => radicalAlgebra (A.rules.K z)
  | .pencil B => B.centralizer z

theorem le (z : A.Index) : A.rules.K z ≤ v.K z := by
  cases v with
  | radical => exact le_radicalAlgebra _
  | pencil B => exact fun a ha t ht => B.comm z t ht a ha

theorem proper (z : A.Index) : v.K z ≠ ⊤ := by
  cases v with
  | radical _ h => exact h z
  | pencil B => exact B.proper z

theorem normal (z : A.Index) (g : G) (x : Corner (A.c (A.action.act z g))) :
    x ∈ v.K (A.action.act z g) ↔ stepEquiv A.rules z g x ∈ v.K z := by
  cases v with
  | radical => exact normal_radicalAlgebra A.rules z g x
  | pencil B => exact B.normal z g x

def leaves : Leaves (vertex P R d).motion A.action A.c where
  equivariance := A.rules.equivariance
  K := v.K
  proper := v.proper
  U := A.rules.U
  V := A.rules.V
  identity z := v.le z (A.rules.identity z)
  product z g h := v.le z (A.rules.product z g h)
  normal := v.normal

theorem source (z : A.Index) (g : G) : A.rules.S z g ⊆ v.leaves.S z g :=
  fun _ h => v.le z h

theorem target (z : A.Index) (g : G) : A.rules.T z g ⊆ v.leaves.T z g := by
  rintro _ ⟨a, h, rfl⟩
  exact ⟨a, v.source z g h, rfl⟩

/-- Keep the child indices, action and correction units definitionally unchanged. -/
def result : Demand P R x y d where
  n := A.n
  pos := A.pos
  action := A.action
  trans := A.trans
  c := A.c
  rules := v.leaves
  source h z := v.source z _ (A.source h z)
  target h z := v.target z _ (A.target h z)

theorem linear (h : ∀ z, Subalgebra.center F (Corner (A.c z)) ≤ A.rules.K z) :
    ∀ z, Subalgebra.center F (Corner (v.result.c z)) ≤ v.result.rules.K z :=
  fun z => (h z).trans (v.le z)

theorem size : v.result.size = A.size := rfl

end Relaxation

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
