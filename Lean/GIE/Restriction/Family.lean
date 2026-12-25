module

public import GIE.Restriction.Project
public import GIE.Pieces.Transport

@[expose] public section

/-! # A seed coset on its own domain

Store the generators as permutations fixing the complement of the
first seed set. The stored representative maps the second set to the first.
Its inverse has the forward direction used in the graph statement. -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Boundary GIE.Closure
open scoped Classical

structure Family {n : ℕ} (A B : Scene n) (t : ℕ) where
  generators : List (Perm (Subtype A.seed))
  small : GammaHat t (listGroup generators)
  rep : Subtype B.seed ≃ Subtype A.seed

namespace Family
variable {n t : ℕ} {A B : Scene n} (a : Family A B t)

def accepts (q : Maps n) : Prop :=
  ∃ g ∈ listGroup a.generators, ∀ x : Subtype B.seed, (g (a.rep x)).val = q x.val

def Table := {p : Maps n // ∀ x : Subtype B.seed, p x.val = (a.rep x).val}

theorem encodable : Nonempty a.Table := by
  obtain ⟨p,_,e⟩ := Pieces.Cut.extend a.rep
  exact ⟨p,e⟩

variable (w : a.Table)

def ambient (w : a.Table) : Candidate n t where
  z := ⟨a.generators.map Perm.ofSubtype,w.val⟩
  small := by
    rw [listGroup_map]
    exact GammaHat.of_surjective (Perm.ofSubtype.subgroupMap _)
      (Perm.ofSubtype.subgroupMap_surjective _) a.small

def request (w : a.Table) (h : 5 ≤ t) : Expansion := ⟨n,t,h,A,B,some (a.ambient w)⟩

theorem acts (g : Perm (Subtype A.seed)) (x : Subtype B.seed) :
    (Perm.ofSubtype g * (a.ambient w).z.rep) x.val = (g (a.rep x)).val := by
  change Perm.ofSubtype g (w.val x.val) = _
  rw [w.property x,Perm.ofSubtype_apply_coe]

theorem allowed_iff (h : 5 ≤ t) (q : Maps n) :
    (a.request w h).Allowed q ↔ a.accepts q := by
  constructor
  · rintro ⟨z,hz,hq⟩
    obtain ⟨u,rfl⟩ := Candidate.pulls (a := a.ambient w) hz
    have e : u.val ∈ listGroup (a.generators.map Perm.ofSubtype) := u.property
    rw [listGroup_map] at e
    obtain ⟨g,hg,eg⟩ := e
    refine ⟨g,hg,fun x => ?_⟩
    rw [← a.acts w,eg]
    exact hq x.val x.property
  · rintro ⟨g,hg,e⟩
    have m : Perm.ofSubtype g ∈ listGroup (a.ambient w).z.generators := by
      change _ ∈ listGroup (a.generators.map Perm.ofSubtype)
      rw [listGroup_map]
      exact ⟨g,hg,rfl⟩
    refine ⟨Perm.ofSubtype g * (a.ambient w).z.rep,?_,fun i hi =>
      (a.acts w g ⟨i,hi⟩).trans (e ⟨i,hi⟩)⟩
    change _ ∈ (a.ambient w).z.solutions
    rw [GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
    exact m

end Family
end GIE.Lift
