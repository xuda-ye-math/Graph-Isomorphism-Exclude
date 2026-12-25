module

public import GITheory.Auxiliary.SingleExponential.Coloring.Universal

@[expose] public section

/-!
# Encoding arbitrary labels by relations on the universal domain

Fix a representative in each label orbit. For a label in that orbit,
the row of a test records all its images under elements taking the
representative to this label. A group element moves only the column
index. Equality of the rows recovers equality of the labels by the
universal orbit criterion.
-/

namespace GI.Auxiliary.SingleExponential.Representation.Label

open Equiv Coloring

variable {G X L : Type*} [Group G] (ρ : G →* Perm L)

def orbit : Setoid L where
  r x y := ∃ g, ρ g x = y
  iseqv := ⟨fun x => ⟨1,by simp⟩,by
    rintro x _ ⟨g,rfl⟩
    exact ⟨g⁻¹,by simp⟩,by
    rintro x _ _ ⟨g,rfl⟩ ⟨k,rfl⟩
    exact ⟨k*g,by simp⟩⟩

abbrev Classes := Quotient (orbit ρ)

def ticket (x : L) : Classes ρ := Quotient.mk _ x

noncomputable def base (x : L) := (ticket ρ x).out

@[simp] theorem ticket_act (g : G) (x : L) : ticket ρ (ρ g x) = ticket ρ x :=
  (Quotient.sound (show (orbit ρ) x (ρ g x) from ⟨g,rfl⟩)).symm

@[simp] theorem base_act (g : G) (x : L) : base ρ (ρ g x) = base ρ x :=
  congrArg Quotient.out (ticket_act ρ g x)

theorem lift (x : L) : ∃ g, ρ g (base ρ x) = x := Quotient.exact (Quotient.out_eq (ticket ρ x))

def stabilizer (x : L) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := by simp
  mul_mem' {g k} hg hk := by
    change ρ (g*k) x = x
    rw [map_mul,Perm.mul_apply,show ρ k x = x from hk]
    exact hg
  inv_mem' {g} hg := by
    change ρ g⁻¹ x = x
    rw [map_inv,Perm.inv_def]
    exact (ρ g).symm_apply_eq.mpr (Eq.symm hg)

variable [Fintype X] [DecidableEq X] (π : G →* Perm X)

def row (x : L) (u v : Domain X) : Prop :=
  ∃ g, ρ g (base ρ x) = x ∧ move X (π g) u = v

theorem row_act (x : L) (u v : Domain X) (a : G) :
    row ρ π (ρ a x) u (move X (π a) v) ↔ row ρ π x u v := by
  constructor
  · rintro ⟨g,hg,he⟩
    rw [base_act] at hg
    exact ⟨a⁻¹*g,by rw [map_mul,map_inv,Perm.mul_apply,hg]; simp,
      by rw [map_mul,map_inv,map_mul,map_inv,Perm.mul_apply,he]; simp⟩
  rintro ⟨g,hg,he⟩
  exact ⟨a*g,by rw [base_act,map_mul,Perm.mul_apply,hg],by rw [map_mul,map_mul,Perm.mul_apply,he]⟩

theorem distinguish (hπ : Function.Injective π) {x y : L}
    (ht : ticket ρ x = ticket ρ y)
    (h : ∀ u v, row ρ π x u v → row ρ π y u v) : x = y := by
  obtain ⟨a,ha⟩ := lift ρ x
  obtain ⟨b,hb⟩ := lift ρ y
  have he : base ρ x = base ρ y := congrArg Quotient.out ht
  rw [he] at ha
  let K := stabilizer ρ (base ρ y)
  have hm : π (b⁻¹*a) ∈ K.map π := by
    rw [← orbitPreserving_eq (K.map π)]
    intro u
    obtain ⟨k,hk,hv⟩ := h u _ ⟨a,he.symm ▸ ha,rfl⟩
    refine ⟨π (b⁻¹*k),⟨b⁻¹*k,?_,rfl⟩,?_⟩
    · change ρ (b⁻¹*k) (base ρ y) = base ρ y
      rw [map_mul,map_inv,Perm.mul_apply,hk,Perm.inv_def]
      exact (ρ b).symm_apply_eq.mpr hb.symm
    rw [map_mul,map_mul,map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,hv]
  obtain ⟨k,hk,hk'⟩ := hm
  have hh : ρ k (base ρ y) = base ρ y := hk
  rw [hπ hk',map_mul,map_inv,Perm.mul_apply,ha,Perm.inv_def] at hh
  exact ((ρ b).symm_apply_eq.mp hh).trans hb

end GI.Auxiliary.SingleExponential.Representation.Label
