module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Comparison

@[expose] public section

/-!
# The regular probe as a second instance of homogeneous transport

One fixed vector in the operator algebra recovers the denominator.
The top is trivial. The support permutation is the restriction of the
comparison permutation to the old top kernel.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open scoped IsMulCommutative

variable {p d n t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G) [(listGroup s).Normal]
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    (a : Labels N s)

abbrev trivialTop : GI.Abelian.Types.image a →* Unit := 1

include hs in
theorem regular_model :
    ∃ D : Split.Model (Regular.action (component a)) (trivialTop N s a).ker,
      Function.Injective D.σ ∧ finrank (ZMod p) D.U = degree a := by
  obtain ⟨σ,hi,hσ,m,hm,e,he⟩ := (Regular.principal a (semisimple_normal hs _)).2.2
  let K := (trivialTop N s a).ker
  have hir : GI.Linear.Irreducible (σ.comp K.subtype) := by
    refine ⟨hσ.nontrivial,fun W hw => hσ.invariant _ ?_⟩
    intro g x hx
    exact hw ⟨g,MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)⟩ x hx
  exact ⟨{ U := GI.Abelian.Types.simple a, σ := σ.comp K.subtype, simple := hir, l := m, pos := hm, e := e, equivariant := fun k x => he k.val x },
    hi.comp K.subtype_injective,rfl⟩

variable {Q X I M : Type} [Group Q] [Finite I] [DecidableEq X]
    [AddCommGroup M] [Module (ZMod p) M] {σ : LinearRight (ZMod p) N.G M}
    {L : GI.Abelian.Types.Layer σ N.action (listGroup s) I}
    {D : L.LocalPoints X} (r : D.Scan)
    (π : Projection (listGroup s) Q) (v : Q →* Equiv.Perm (Fin t))
    (hv : Function.Injective v)

def probePerm := (sitePerm N s hs a r).comp (includeKernel a)

include π hv in
theorem probe_kernel :
    (probePerm N s hs a r).ker ≤ (component a).left.rangeRestrict.ker := by
  rw [MonoidHom.ker_rangeRestrict,← kernelMap_kernel]
  intro g hg
  have h₁ : includeKernel a g ∈ (localTop N s a π v).ker := by
    rw [localTop_kernel N s a π v hv,MonoidHom.mem_ker,topMap_kernel]
    exact g.property
  have h₂ := support_kernel N s hs a r π v hv (show includeKernel a g ∈
    (localTop N s a π v).ker ⊓ (sitePerm N s hs a r).ker from ⟨h₁,hg⟩)
  exact Subtype.ext (MonoidHom.mem_ker.mp h₂)

def probeInput :
    Relative (regularFrame N s a) (degree a) (r.site a).length t where
  G := GI.Abelian.Types.image a
  finite := Finite.of_surjective _ (component a).left.rangeRestrict_surjective
  Q := Unit
  denote := (component a).left.rangeRestrict
  onto := (component a).left.rangeRestrict_surjective
  bounded := N.bounded.section_of (Projection.factor_section N.action a)
  top := trivialTop N s a
  projects := fun _ => ⟨1,Subsingleton.elim _ _⟩
  linear := Regular.action (component a)
  acts := fun _ _ => rfl
  faithful := (Regular.faithful (component a)).comp (trivialTop N s a).ker.subtype_injective
  model := regular_model N s hs a
  positive := degree_pos a
  output := 1
  localPart := probePerm N s hs a r
  supported := inf_le_right.trans (probe_kernel N s hs a r π v hv)
  reads _ := iff_of_true rfl (Subsingleton.elim _ _)
  roots := (regularFrame N s a).gens
  kernel := by rw [(regularFrame N s a).generated]; exact (top_unique (fun _ _ => rfl)).symm

end GI.Vector.Affine.Frame.Types
