module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Fixed

@[expose] public section

/-!
# Genuine linear actions on a fixed coordinate

The action on the original stabilizer is linear even when a larger
ambient group acts only projectively. Equality on this coordinate
is precisely the equality used in the global chart.
-/

namespace GI.Vector.Affine.Frame.Coordinate.Chart

open GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

structure Action (C : Chart N) (i : Fin C.count) (F V : Type)
    [Field F] [AddCommGroup V] [Module F V] where
  ρ : LinearRight F (C.labels.stabilizer i) V
  π : N.V → V
  read_eq : ∀ v w, C.read i v = C.read i w ↔ π v = π w
  equiv : ∀ g v, ρ.act g (π v) = π (N.action.act g.val v)

namespace Action

variable {C : Chart N} {i : Fin C.count} {F V : Type}
    [Field F] [AddCommGroup V] [Module F V] (A : C.Action i F V)

def lines (v w : V) : Set (C.labels.stabilizer i) :=
  {g | ∃ c : Fˣ, (c : F) • A.ρ.act g v = w}

theorem fixed_iff (x : N.VectorPair) (g : C.labels.stabilizer i) :
    g ∈ C.fixed x i ↔ A.ρ.act g (A.π x.source) = A.π x.target := by
  rw [A.equiv]
  exact A.read_eq _ _

theorem fixed_subset (x : N.VectorPair) :
    C.fixed x i ⊆ A.lines (A.π x.source) (A.π x.target) := by
  intro g hg
  refine ⟨1,?_⟩
  rw [Units.val_one,one_smul]
  exact (A.fixed_iff _ _).mp hg

end Action
end GI.Vector.Affine.Frame.Coordinate.Chart
