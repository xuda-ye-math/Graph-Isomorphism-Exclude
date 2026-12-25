module

public import GITheory.Graph.Flags

@[expose] public section

/-!
# Passing from flags to the new vertices

The first string has one position for each ordered pair of flags. Its two
colors record whether their second endpoints are equal. Its stabilizer acts
on the classes, which are in bijection with the new vertices.
-/

namespace GI.Graph

variable {V : Type*} {G : SimpleGraph V} {R : Set V} {k : ℕ}

/-- Equality of second endpoints is the equivalence relation used for the first filter. -/
abbrev EndpointRel (G : SimpleGraph V) (R : Set V) (k : ℕ) :=
  Setoid.ker (endpoint (G := G) (R := R) (k := k))

noncomputable def endpointClasses (G : SimpleGraph V) (R : Set V) (k : ℕ) :
    Quotient (EndpointRel G R k) ≃ frontier G R k :=
  Setoid.quotientKerEquivOfSurjective endpoint endpoint_surjective

@[simp] theorem endpointClasses_mk (f : Flag G R k) :
    endpointClasses G R k (Quotient.mk _ f) = endpoint f := rfl

def RespectsEndpoints (τ : Equiv.Perm (Flag G R k)) : Prop :=
  ∀ f g, endpoint (τ f) = endpoint (τ g) ↔ endpoint f = endpoint g

/-- Conjugate the class permutation along the bijection with new vertices. -/
noncomputable def endpointPerm (τ : Equiv.Perm (Flag G R k)) (hτ : RespectsEndpoints τ) :
    Equiv.Perm (frontier G R k) :=
  (endpointClasses G R k).permCongr (Quotient.congr τ (fun f g => (hτ f g).symm))

@[simp] theorem endpointPerm_apply (τ : Equiv.Perm (Flag G R k)) (hτ : RespectsEndpoints τ)
    (f : Flag G R k) : endpointPerm τ hτ (endpoint f) = endpoint (τ f) := by
  rw [endpointPerm, Equiv.permCongr_apply, ← endpointClasses_mk f, Equiv.symm_apply_apply]
  rfl

theorem endpointPerm_unique (τ : Equiv.Perm (Flag G R k)) (hτ : RespectsEndpoints τ)
    (υ : Equiv.Perm (frontier G R k)) (hυ : ∀ f, υ (endpoint f) = endpoint (τ f)) :
    υ = endpointPerm τ hτ := by
  apply Equiv.Perm.ext
  intro y
  obtain ⟨f, rfl⟩ := endpoint_surjective y
  exact (hυ f).trans (endpointPerm_apply _ _ _).symm

theorem respectsEndpoints_iff (τ : Equiv.Perm (Flag G R k)) :
    RespectsEndpoints τ ↔ ∃ υ : Equiv.Perm (frontier G R k), ∀ f,
      υ (endpoint f) = endpoint (τ f) := by
  constructor
  · exact fun h => ⟨endpointPerm τ h, endpointPerm_apply _ _⟩
  · rintro ⟨υ, hυ⟩ f g
    rw [← hυ, ← hυ, υ.injective.eq_iff]

/-- The incidence condition between the old and new sets. -/
def Incidence (σ : Equiv.Perm (explored G R k)) (υ : Equiv.Perm (frontier G R k)) : Prop :=
  ∀ a y, G.Adj (σ a).val (υ y).val ↔ G.Adj a.val y.val

/-- The two coordinate maps of a bijection on flags preserve and reflect incidence. -/
theorem incidence_of_flags (σ : Equiv.Perm (explored G R k))
    (υ : Equiv.Perm (frontier G R k)) (τ : Equiv.Perm (Flag G R k))
    (ha : ∀ f, origin (τ f) = σ (origin f)) (hy : ∀ f, endpoint (τ f) = υ (endpoint f)) :
    Incidence σ υ := by
  intro a y
  constructor
  · intro h
    obtain ⟨f, hf⟩ := τ.surjective ⟨(σ a, υ y), h⟩
    have h₁ : origin f = a := σ.injective ((ha f).symm.trans (congrArg origin hf))
    have h₂ : endpoint f = y := υ.injective ((hy f).symm.trans (congrArg endpoint hf))
    rw [← h₁, ← h₂]
    exact flag_adj f
  · intro h
    let f : Flag G R k := ⟨(a, y), h⟩
    have hf := flag_adj (τ f)
    rw [ha, hy] at hf
    exact hf

/-- Conversely, a pair preserving incidence acts on flags by the two coordinates. -/
def mapFlags (σ : Equiv.Perm (explored G R k)) (υ : Equiv.Perm (frontier G R k))
    (h : Incidence σ υ) : Equiv.Perm (Flag G R k) :=
  Equiv.subtypeEquiv (σ.prodCongr υ) (fun p => (h p.1 p.2).symm)

@[simp] theorem origin_mapFlags (σ : Equiv.Perm (explored G R k))
    (υ : Equiv.Perm (frontier G R k)) (h : Incidence σ υ) (f : Flag G R k) :
    origin (mapFlags σ υ h f) = σ (origin f) := rfl

@[simp] theorem endpoint_mapFlags (σ : Equiv.Perm (explored G R k))
    (υ : Equiv.Perm (frontier G R k)) (h : Incidence σ υ) (f : Flag G R k) :
    endpoint (mapFlags σ υ h f) = υ (endpoint f) := rfl

theorem respects_mapFlags (σ : Equiv.Perm (explored G R k))
    (υ : Equiv.Perm (frontier G R k)) (h : Incidence σ υ) :
    RespectsEndpoints (mapFlags σ υ h) :=
  (respectsEndpoints_iff _).mpr ⟨υ, fun _ => rfl⟩

/-- Passing to new vertices loses no information once both coordinates are retained. -/
theorem mapFlags_unique (σ : Equiv.Perm (explored G R k))
    (υ : Equiv.Perm (frontier G R k)) (h : Incidence σ υ) (τ : Equiv.Perm (Flag G R k))
    (ha : ∀ f, origin (τ f) = σ (origin f)) (hy : ∀ f, endpoint (τ f) = υ (endpoint f)) :
    τ = mapFlags σ υ h :=
  Equiv.Perm.ext fun f => flag_ext (ha f) (hy f)

end GI.Graph
