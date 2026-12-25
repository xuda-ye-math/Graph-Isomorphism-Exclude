module

public import GITheory.Position.Batches.Mixed.Restriction

@[expose] public section

/-!
# Mixed letter and local positions in a common wreath product

A type labels the positions of one factor. Local maps lie in a fixed
subgroup for each type. Letter types have trivial local maps and even
outer permutations. This permits different local groups on one domain,
for example by embedding each into its own coordinate of a product.
The actual ambient group below is a subgroup, with no assumed splitting
or presentation of arbitrary elements.
-/

namespace GI.Position.Batches.Mixed

open Equiv

universe v

variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]

structure Layout (G X : Type v) (ι : Type*) [Group G] [Fintype X] [DecidableEq ι] where
  color : X → ι
  letter : ι → Bool
  locals : ι → Subgroup G
  trivial : ∀ i, letter i → locals i = ⊥
  large : ∀ i, letter i → 5 ≤ (Finset.univ.filter fun x => color x = i).card

namespace Layout

variable (A : Layout G X ι)

def fiber (i : ι) : Finset X := Finset.univ.filter fun x => A.color x = i

omit [DecidableEq X] in
@[simp] theorem mem_fiber (x : X) (i : ι) : x ∈ A.fiber i ↔ A.color x = i := by
  simp [fiber]

omit [DecidableEq X] in
theorem stable_fiber {π : Perm X} (h : ∀ x, A.color (π x) = A.color x) (i : ι) :
    Stable π (A.fiber i) := fun x => by rw [mem_fiber,mem_fiber,h]

def preserving : Subgroup (Wreath G X) where
  carrier := {p | (∀ x, A.color (p.outer x) = A.color x) ∧ ∀ x, p.base x ∈ A.locals (A.color x)}
  one_mem' := ⟨fun _ => rfl,fun _ => Subgroup.one_mem _⟩
  mul_mem' {p q} hp hq := by
    constructor
    · intro x
      rw [Wreath.mul_outer,Perm.mul_apply,hp.1,hq.1]
    · intro x
      have h := hq.2 (p.outer⁻¹ x)
      have he := hp.1 (p.outer⁻¹ x)
      rw [Perm.inv_def,Equiv.apply_symm_apply] at he
      rw [Perm.inv_def,← he] at h
      exact Subgroup.mul_mem _ (hp.2 x) h
  inv_mem' {p} hp := by
    constructor
    · intro x
      have h := hp.1 (p.outer⁻¹ x)
      rw [Perm.inv_def,Equiv.apply_symm_apply] at h
      exact h.symm
    · intro x
      have h := hp.2 (p.outer x)
      rw [hp.1] at h
      exact Subgroup.inv_mem _ h

def signs : A.preserving →* ({i : ι // A.letter i} → ℤˣ) :=
  MonoidHom.pi fun i => Perm.sign.comp
    (maskHom ((Wreath.projection G X).comp A.preserving.subtype) (A.fiber i.val)
      (fun p => A.stable_fiber p.property.1 i.val))

def ambient : Subgroup (Wreath G X) := A.signs.ker.map A.preserving.subtype

abbrev action : A.ambient →* Wreath G X := A.ambient.subtype

theorem ambient_iff (p : Wreath G X) :
    p ∈ A.ambient ↔ ∃ h : ∀ x, A.color (p.outer x) = A.color x,
      (∀ x, p.base x ∈ A.locals (A.color x)) ∧
      ∀ i, A.letter i → Perm.sign (mask p.outer (A.fiber i) (A.stable_fiber h i)) = 1 := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.property.1,q.property.2,fun i hi => congrFun (MonoidHom.mem_ker.mp hq) ⟨i,hi⟩⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨p,h₁,h₂⟩,MonoidHom.mem_ker.mpr (funext fun i => h₃ i.val i.property),rfl⟩

theorem color_eq (g : A.ambient) (x : X) : A.color (g.val.outer x) = A.color x :=
  ((A.ambient_iff _).mp g.property).choose x

theorem local_mem (g : A.ambient) (x : X) : g.val.base x ∈ A.locals (A.color x) :=
  ((A.ambient_iff _).mp g.property).choose_spec.1 x

theorem no_letter_base (g : A.ambient) {x : X} (h : A.letter (A.color x)) :
    g.val.base x = 1 := by
  have he := A.local_mem g x
  rw [A.trivial _ h, Subgroup.mem_bot] at he
  exact he

theorem letter_sign (g : A.ambient) (i : ι) (h : A.letter i) :
    Perm.sign (mask g.val.outer (A.fiber i) (A.stable_fiber (A.color_eq g) i)) = 1 :=
  ((A.ambient_iff _).mp g.property).choose_spec.2 i h

end Layout
end GI.Position.Batches.Mixed
