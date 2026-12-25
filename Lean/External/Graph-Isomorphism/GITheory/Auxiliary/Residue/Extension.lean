module

public import GITheory.Auxiliary.Residue.Step

@[expose] public section

/-!
# Exact meaning of the simultaneous relation test

Both coordinate projections of the paired algebra are surjective
onto the intended algebras. A coherent pair has injective projections,
so the two projections give the unique prescribed isomorphism.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]
variable {G : Type*} [Group G]

namespace Rule

variable (P : Rule F G D A B)

def source (d : D) : P.subject := ⟨P.left d,Algebra.subset_adjoin ⟨d,rfl⟩⟩

def Extends (g : G) (f : P.subject ≃ₐ[F] P.target) : Prop :=
  ∀ d, (f (P.source d)).val = P.right (P.action.act g d)

variable {P} {g : G} {f : P.subject ≃ₐ[F] P.target}

def locus (f : P.subject ≃ₐ[F] P.target) : Subalgebra F (A × B) :=
  (P.subject.val.prod (P.target.val.comp f.toAlgHom)).range

theorem belongs {x : A} {y : B} :
    (x,y) ∈ P.locus f ↔ ∃ a : P.subject, a.val = x ∧ (f a).val = y := by
  change (∃ a : P.subject, (a.val,(f a).val) = (x,y)) ↔ _
  simp only [Prod.mk.injEq]

theorem Extends.subset (e : P.Extends g f) : P.combined g ≤ P.locus f := by
  apply Algebra.adjoin_le
  rintro _ ⟨x,rfl⟩
  exact belongs.mpr ⟨P.source x,rfl,e x⟩

theorem Extends.value (e : P.Extends g f) (x : P.subject) (y : B)
    (h : (x.val,y) ∈ P.combined g) : (f x).val = y := by
  obtain ⟨z,he,hy⟩ := belongs.mp (e.subset h)
  exact (Subtype.ext he : z = x) ▸ hy

theorem Extends.unique (e : P.Extends g f) {l : P.subject ≃ₐ[F] P.target}
    (e' : P.Extends g l) : f = l := by
  ext x
  have h : x.val ∈ (P.combined g).map (AlgHom.fst F A B) :=
    (P.first_range g).ge x.property
  obtain ⟨⟨a,b⟩,hab,he⟩ := h
  change a = x.val at he
  subst a
  exact (e.value x b hab).trans (e'.value x b hab).symm

theorem Extends.coherent (e : P.Extends g f) : P.coherent g := by
  rintro ⟨x,y⟩ h
  obtain ⟨z,rfl,rfl⟩ := belongs.mp (e.subset h)
  change z.val = 0 ↔ (f z).val = 0
  exact ⟨fun he => by rw [show z = 0 from Subtype.ext he,map_zero]; rfl,
    fun he => congrArg Subtype.val (f.injective
      ((show f z = 0 from Subtype.ext he).trans (map_zero f).symm))⟩

def fst (P : Rule F G D A B) (g : G) : P.combined g →ₐ[F] P.subject :=
  ((AlgHom.fst F A B).comp (P.combined g).val).codRestrict P.subject
    (fun z => (P.first_range g).le (Subalgebra.mem_map.mpr ⟨_,z.property,rfl⟩))

def snd (P : Rule F G D A B) (g : G) : P.combined g →ₐ[F] P.target :=
  ((AlgHom.snd F A B).comp (P.combined g).val).codRestrict P.target
    (fun z => (P.second_range g).le (Subalgebra.mem_map.mpr ⟨_,z.property,rfl⟩))

theorem coherent.first (h : P.coherent g) : Function.Bijective (P.fst g) := by
  constructor
  · intro x y e
    have h₁ : x.val.1 = y.val.1 := congrArg Subtype.val e
    have h₂ : x.val.2 = y.val.2 :=
      sub_eq_zero.mp ((h _ (x-y).property).mp (sub_eq_zero.mpr h₁))
    exact Subtype.ext (Prod.ext h₁ h₂)
  · intro x
    obtain ⟨y,hy,he⟩ := (P.first_range g).ge x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem coherent.second (h : P.coherent g) : Function.Bijective (P.snd g) := by
  constructor
  · intro x y e
    have h₂ : x.val.2 = y.val.2 := congrArg Subtype.val e
    have h₁ : x.val.1 = y.val.1 :=
      sub_eq_zero.mp ((h _ (x-y).property).mpr (sub_eq_zero.mpr h₂))
    exact Subtype.ext (Prod.ext h₁ h₂)
  · intro x
    obtain ⟨y,hy,he⟩ := (P.second_range g).ge x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem extension_iff : P.coherent g ↔ ∃! f, P.Extends g f := by
  refine ⟨fun h => ?_,fun ⟨_,he,_⟩ => he.coherent⟩
  let a := AlgEquiv.ofBijective (P.fst g) h.first
  let b := AlgEquiv.ofBijective (P.snd g) h.second
  have he : P.Extends g (a.symm.trans b) := by
    intro d
    let z : P.combined g := ⟨P.pair g d,Algebra.subset_adjoin ⟨d,rfl⟩⟩
    change (b (a.symm (a z))).val = _
    rw [a.symm_apply_apply]
    rfl
  exact ⟨_,he,fun _ hl => hl.unique he⟩

end Rule

end GI.Auxiliary.Residue
