module

public import GITheory.Auxiliary.Residue.Extension
public import GITheory.Auxiliary.Residue.Ranks

@[expose] public section

/-!
# Spatial implementation of a prescribed rule

The generator equations extend to all paired word evaluations.
In the semisimple case it suffices to compare ranks under the
unique algebra isomorphism. The necessary condition holds without
a semisimplicity assumption.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {G : Type*} [Group G]
variable {W X : Type*} [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

namespace Rule

variable (P : Rule F G D (End F W) (End F X))

def Implements (g : G) (f : W →ₗ[F] X) := Intertwiner.Valid (⇑P.left)
  (fun d => P.right (P.action.act g d)) f

def spatial (g : G) := ∃ f, P.Implements g f

variable {P} {g : G} {f : W →ₗ[F] X}

theorem Implements.all (h : P.Implements g f) (z : End F W × End F X) (hz : z ∈ P.combined g) :
    ∀ v, f (z.1 v) = z.2 (f v) := by
  refine Algebra.adjoin_induction (p := fun z _ => ∀ v, f (z.1 v) = z.2 (f v))
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨d,rfl⟩
    exact h.2 d
  · intro c v
    exact f.map_smul c v
  · intro x y _ _ hx hy v
    change f (x.1 v + y.1 v) = x.2 (f v) + y.2 (f v)
    rw [map_add,hx,hy]
  · intro x y _ _ hx hy v
    change f (x.1 (y.1 v)) = x.2 (y.2 (f v))
    rw [hx,hy]

theorem spatial.coherent (h : P.spatial g) : P.coherent g := by
  obtain ⟨f,hf⟩ := h
  intro z hz
  constructor
  · intro e
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hf.1.surjective y
    rw [← hf.all z hz,e,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  · intro e
    apply LinearMap.ext
    intro x
    apply hf.1.injective
    rw [hf.all z hz,e,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

def Ranked (u : P.subject ≃ₐ[F] P.target) : Prop :=
  ∀ e : Label P.subject, weight e.val.val = weight (u e.val).val

theorem Extends.graph {u : P.subject ≃ₐ[F] P.target}
    (h : P.Extends g u) (x : P.subject) : (x.val,(u x).val) ∈ P.combined g := by
  obtain ⟨⟨a,b⟩,hab,he⟩ := (P.first_range g).ge x.property
  change a = x.val at he
  subst a
  rw [h.value x b hab]
  exact hab

variable {u : P.subject ≃ₐ[F] P.target}

theorem spatial.ranked [Finite F] [Module.Finite F W] [Module.Finite F X] (h : P.spatial g)
    (hu : P.Extends g u) : Ranked (P := P) u := by
  obtain ⟨f,hf⟩ := h
  intro e
  exact weight_eq hf.1 (e.property.1.map P.subject.val)
    (e.property.1.map (P.target.val.comp u.toAlgHom)) (hf.all _ (hu.graph e.val))

theorem spatial_of_ranked [Finite W] [Finite X] [Finite P.subject] [IsSemisimpleRing P.subject]
    (hu : P.Extends g u) (hr : Ranked (P := P) u) : P.spatial g := by
  obtain ⟨f,hb,hf⟩ := isomorphic P.subject.val (P.target.val.comp u.toAlgHom) hr
  refine ⟨f,hb,fun d x => ?_⟩
  change f (P.left d x) = P.right (P.action.act g d) (f x)
  rw [← hu d]
  exact hf (P.source d) x

end Rule

end GI.Auxiliary.Residue
