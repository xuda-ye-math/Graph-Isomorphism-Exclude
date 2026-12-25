module

public import GITheory.Vector.Affine.Principal.Layer

@[expose] public section

/-!
# Independent simple quotients of a linear action

Each slot is detected by the action of a subgroup whose layer
algebra is simple. Conjugation only needs to lift on the linear
image. This allows the representation to have a kernel.
-/

namespace GI.Vector.Source

open GI.FiniteAlgebra

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]

structure Independent (ρ : LinearRight F G V) (T : I → Type) [∀ i, Group (T i)] where
  D : Subgroup G
  U : I → Subgroup G
  below : ∀ i, U i ≤ D
  f : D →* ∀ i, T i
  onto : Function.Surjective f
  simple : ∀ i, IsSimpleRing (ρ.layerAlgebra (U i))
  hits : ∀ i t, ∃ u : U i, f (Subgroup.inclusion (below i) u) i = t
  conjugates : ∀ (i : I) (g : D) (u : U i), ∃ v : U i,
    ρ.left v.val = ρ.left (g.val⁻¹ * u.val * g.val) ∧
    f (Subgroup.inclusion (below i) v) i =
      (f g i)⁻¹ * f (Subgroup.inclusion (below i) u) i * f g i
  detects : ∀ (i : I) (u v : U i), ρ.left u.val = ρ.left v.val →
    f (Subgroup.inclusion (below i) u) i = f (Subgroup.inclusion (below i) v) i

end GI.Vector.Source
