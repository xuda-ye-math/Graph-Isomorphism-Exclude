module

public import GITheory.Group.Cover
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Matching a subgroup on a set of letters

A permutation matches if it agrees there with an element of the
subgroup fixing the set as a whole. The witness need not be unique.
Both the permutation and every allowed witness permute the set.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

variable {G X : Type*} [Group G] (π : G →* Equiv.Perm X) (K : Subgroup G) (A : Set X)

def mask : Subgroup G where
  carrier := {g | ∀ x, π g x ∈ A ↔ x ∈ A}
  one_mem' x := by simp
  mul_mem' {g h} hg hh x := by
    rw [map_mul,Equiv.Perm.mul_apply]
    exact (hg _).trans (hh _)
  inv_mem' {g} hg x := by
    simpa only [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply]
      using (hg (π g⁻¹ x)).symm

def agrees (g h : G) := ∀ x ∈ A, π g x = π h x

variable {π A} {g h a b : G}

theorem agrees.inv (e : agrees π A g a) (ha : a ∈ mask π A) : agrees π A g⁻¹ a⁻¹ := by
  intro x hx
  have he := e (π a⁻¹ x) (((mask π A).inv_mem ha _).mpr hx)
  apply (π g).injective
  rw [he]
  simp only [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one]

theorem agrees.mul (e : agrees π A g a) (f : agrees π A h b) (hb : b ∈ mask π A) :
    agrees π A (g*h) (a*b) := by
  intro x hx
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,f x hx]
  exact e _ ((hb x).mpr hx)

theorem agrees.stable (e : agrees π A g a) (ha : a ∈ mask π A) : g ∈ mask π A := by
  intro x
  constructor
  · intro hx
    have hi := e.inv ha (π g x) hx
    rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one,Equiv.Perm.one_apply] at hi
    exact hi.symm ▸ ((mask π A).inv_mem
      ha (π g x)).mpr hx
  · intro hx
    rw [e x hx]
    exact (ha x).mpr hx

variable (π A)

def gate : Subgroup G where
  carrier := {g | ∃ a ∈ K ⊓ mask π A, agrees π A g a}
  one_mem' := ⟨1,Subgroup.one_mem _,fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨a,ha,e⟩ ⟨b,hb,f⟩
    exact ⟨a*b,(K ⊓ mask π A).mul_mem ha hb,e.mul f hb.2⟩
  inv_mem' := by
    rintro g ⟨a,ha,e⟩
    exact ⟨a⁻¹,(K ⊓ mask π A).inv_mem ha,e.inv ha.2⟩

theorem gate_le : gate π K A ≤ mask π A := by
  rintro g ⟨a,ha,e⟩
  exact e.stable ha.2

theorem inf_gate : K ⊓ gate π K A = K ⊓ mask π A := by
  refine le_antisymm (inf_le_inf_left _ (gate_le π K A)) ?_
  exact fun g hg => ⟨hg.1,g,hg,fun _ _ => rfl⟩

theorem gate_empty : gate π K ∅ = ⊤ :=
  top_unique fun _ _ => ⟨1,Subgroup.one_mem _,fun _ h => False.elim h⟩

theorem gate_univ (hi : Function.Injective π) : gate π K Set.univ = K := by
  apply le_antisymm
  · rintro g ⟨a,ha,e⟩
    have h : g = a := hi (Equiv.ext fun x => e x (Set.mem_univ _))
    exact h.symm ▸ ha.1
  · exact fun g hg => ⟨g,⟨hg,fun _ => Iff.rfl⟩,fun _ _ => rfl⟩

end GI.Auxiliary.SingleExponential.Components.Covering
