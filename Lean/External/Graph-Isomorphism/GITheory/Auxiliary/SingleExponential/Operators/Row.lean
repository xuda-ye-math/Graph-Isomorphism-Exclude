module

public import GITheory.Auxiliary.SingleExponential.Representation.Labels

@[expose] public section

/-!
# Rows with an explicit origin

An orbit search supplies the base label. Substituting a different base
permutes the row indices and preserves separation of the columns.
-/

namespace GI.Auxiliary.SingleExponential.Representation.Label

open Equiv Coloring

variable {G X L : Type*} [Group G] [Fintype X] [DecidableEq X]
    (ρ : G →* Perm L) (π : G →* Perm X)

def rowFrom (x₀ x : L) (u v : Domain X) : Prop :=
  ∃ g, ρ g x₀ = x ∧ move X (π g) u = v

theorem diagonal (x₀ : L) (u : Domain X) : rowFrom ρ π x₀ x₀ u u :=
  ⟨1,by simp,by simp⟩

theorem rowFrom_act (x₀ x : L) (u v : Domain X) (a : G) :
    rowFrom ρ π x₀ (ρ a x) u (move X (π a) v) ↔ rowFrom ρ π x₀ x u v := by
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨a⁻¹*g,by rw [map_mul,map_inv,Perm.mul_apply,hg]; simp,
      by rw [map_mul,map_inv,map_mul,map_inv,Perm.mul_apply,he]; simp⟩
  rintro ⟨g,hg,he⟩
  exact ⟨a*g,by rw [map_mul,Perm.mul_apply,hg],by rw [map_mul,map_mul,Perm.mul_apply,he]⟩

theorem change_origin {x₀ x : L} {a : G} (ha : ρ a (base ρ x) = x₀)
    (u v : Domain X) : row ρ π x u v ↔ rowFrom ρ π x₀ x (move X (π a) u) v := by
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨g*a⁻¹,by rw [map_mul,map_inv,Perm.mul_apply,← ha]; simpa,
      by rw [map_mul,map_inv,map_mul,map_inv,Perm.mul_apply]; simpa⟩
  rintro ⟨g,hg,he⟩
  exact ⟨g*a,by rw [map_mul,Perm.mul_apply,ha,hg],by rw [map_mul,map_mul,Perm.mul_apply,he]⟩

theorem distinguishFrom (hπ : Function.Injective π) {x₀ x y : L}
    (hx : ∃ g, ρ g x₀ = x)
    (h : ∀ u v, rowFrom ρ π x₀ x u v → rowFrom ρ π x₀ y u v) : x = y := by
  obtain ⟨b,rfl⟩ := hx
  obtain ⟨u⟩ := domain_nonempty (X := X)
  obtain ⟨c,rfl,_⟩ := h u _ ⟨b,rfl,rfl⟩
  obtain ⟨a,ha⟩ := lift ρ x₀
  have e (g : G) : ρ a (base ρ (ρ g x₀)) = x₀ := by rw [base_act,ha]
  exact distinguish ρ π hπ (by rw [ticket_act,ticket_act])
    fun u v hu => (change_origin ρ π (e c) u v).mpr
      (h _ _ ((change_origin ρ π (e b) u v).mp hu))

end GI.Auxiliary.SingleExponential.Representation.Label
