module

public import GITheory.Abelian.Types.Stitch

@[expose] public section

/-!
# Independent transport and the correlated lifts

Solving the projected table gives precisely the tops of enlarged solutions.
The original solution set is the inverse image of the intersection between
the joint image and the enlarged solution set.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

variable (x y : V)

def seek := {z : p.enlarged ρ | (p.linear ρ).act z x = y}

def intersection := ↑(p.original ρ).range ∩ p.seek ρ x y

theorem restoration :
    (p.original ρ) ⁻¹' p.intersection ρ x y = {g | ρ.act g x = y} := by
  ext g
  exact and_iff_right (show p.original ρ g ∈ (p.original ρ).range from ⟨g,rfl⟩)

theorem lift_kernel (g : G) :
    g ∈ (p.original ρ).ker ↔ g ∈ H ∧ ∀ v, ρ.act g v = v := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    refine ⟨(p.maps_one _).mp ?_,fun v => ?_⟩
    · rw [← p.original_top ρ,h,map_one]
    · rw [← p.original_act,h,LinearRight.act_one]
  · rintro ⟨hg,he⟩
    apply p.ext ρ
    · rw [p.original_top,map_one]
      exact (p.maps_one _).mpr hg
    · intro v
      rw [p.original_act,he,LinearRight.act_one]

variable [Finite V]

theorem seek_iff (z : p.enlarged ρ) :
    z ∈ p.seek ρ x y ↔ ∀ a : Index ρ H,
      (p.linear ρ).act z (column a x).val =
        (column ((p.labels ρ).act a (p.top ρ z)) y).val := by
  change (p.linear ρ).act z x = y ↔ _
  constructor
  · rintro rfl a
    exact (p.column_act ρ z a x).symm
  · intro h
    apply separate (ρ := ρ) (H := H)
    intro b
    obtain ⟨a,rfl⟩ := ((p.labels ρ).actEquiv (p.top ρ z)).surjective b
    exact (p.column_act ρ z a x).trans (h a)

theorem implies_match {z : p.enlarged ρ} (hz : z ∈ p.seek ρ x y) :
    p.top ρ z ∈ Matches (p.labels ρ) (p.projected ρ x y) := by
  rw [p.matches_iff]
  intro a
  obtain ⟨g,hg,he⟩ := p.witness ρ z a
  exact ⟨g,hg,(he _ (column a x).property).trans ((p.seek_iff ρ x y z).mp hz a)⟩

theorem stitch_iff [Fintype (Index ρ H)] (q : Q) (f : Index ρ H → G)
    (hf : ∀ a, p.π (f a) = q) :
    p.stitch ρ q f hf ∈ p.seek ρ x y ↔
      ∀ a, f a ∈ table ρ H x y a ((p.labels ρ).act a q) := by
  rw [p.seek_iff,p.stitch_top]
  apply forall_congr'
  intro a
  rw [p.stitch_act ρ q f hf a (column a x).property]
  exact (and_iff_right (show (action ρ H).act a (f a) = (p.labels ρ).act a q by
    rw [← p.labels_apply,hf])).symm

theorem projection_eq :
    p.top ρ '' p.seek ρ x y = Matches (p.labels ρ) (p.projected ρ x y) := by
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact p.implies_match ρ x y hz
  · intro h
    let _ := finite_index ρ H
    let _ := Fintype.ofFinite (Index ρ H)
    choose f ht hf using (p.matches_iff ρ x y q).mp h
    exact ⟨p.stitch ρ q f ht,(p.stitch_iff ρ x y q f ht).mpr fun a =>
      ⟨by rw [← p.labels_apply,ht],hf a⟩,rfl⟩

end GI.Abelian.Types.Projection
