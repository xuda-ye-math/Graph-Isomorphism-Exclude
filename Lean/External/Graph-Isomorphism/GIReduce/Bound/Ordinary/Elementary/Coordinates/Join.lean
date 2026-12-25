module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Quadruple
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.LinePieces
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Descent

@[expose] public section

/-!
# Joining moving simple slots and fixed abelian slots

The two kinds of slots share one tensor, over a sum of index sets.
The simple-slot labels are supplied by a single-copy system. On the
fixed slots a permuted line basis is required only on the fourth
power. No completeness of a list of group centralizers is assumed.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    (V : X ⊕ J → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (M : TensorMotion F (fun i => V (.inl i)) G)
    (σ : ∀ j, Normalized F G (V (.inr j)))

def perm : G →* Equiv.Perm (X ⊕ J) :=
  (Equiv.Perm.sumCongrHom X J).comp (M.π.prod 1)

def lift (g : G) : ∀ k, V (perm V M g k) ≃ₗ[F] V k
  | .inl i => M.lift g i
  | .inr j => (σ j).act g

def motion : TensorMotion F V G where
  π := perm V M
  lift := lift V M σ
  one := by
    rintro (i|j) v
    · exact M.one i (fun x => v (.inl x))
    exact (σ j).one (v (.inr j))
  mul := by
    rintro g h (i|j)
    · obtain ⟨c,hc⟩ := M.mul g h i
      exact ⟨c,fun v => hc (fun x => v (.inl x))⟩
    obtain ⟨c,hc⟩ := (σ j).act_mul g h
    exact ⟨c,fun v => hc (v (.inr j))⟩

variable (ρ : LinearRight F G U)

structure Realization where
  e : U ≃ₗ[F] ⨂[F] k, V k
  acts : ∀ g, ∃ c : Fˣ, ∀ v,
    e (ρ.act g v) = (c : F) • (motion V M σ).operator g (e v)

variable [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)]

abbrev decomposition (R : Realization V M σ ρ) : Decomposition ρ where
  X := X ⊕ J
  V := V
  e := R.e
  motion := motion V M σ
  acts := R.acts

end GI.Vector.Coordinates.Join
