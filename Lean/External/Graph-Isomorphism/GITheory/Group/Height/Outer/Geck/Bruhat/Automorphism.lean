module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Opposite

@[expose] public section

/-!
# Automorphisms preserve the distinguished opposite

Conjugacy to U and disjointness from U are preserved by an
automorphism stabilizing U. Stabilizing H as well forces the
image of the opposite to equal the original subgroup.
-/

namespace GI.Geck.Bruhat

open Subgroup

variable {G ι : Type*} [Group G]

theorem map_conjSub (e : MulAut G) (g : G) (K : Subgroup G) :
    (conjSub g K).map e.toMonoidHom = conjSub (e g) (K.map e.toMonoidHom) := by
  have he : e.toMonoidHom.comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (e g)).toMonoidHom.comp e.toMonoidHom := by
    ext x
    change e (g*x*g⁻¹) = e g * e x * (e g)⁻¹
    rw [map_mul,map_mul,map_inv]
  rw [conjSub,conjSub,Subgroup.map_map,Subgroup.map_map,he]

namespace Datum

variable (D : Datum G ι) (h : D.Laws) (sep : D.Separated)
  (abelian : ∀ a ∈ D.H, ∀ b ∈ D.H, a*b = b*a)
  (fixed : ∀ x ∈ D.U, (∀ t ∈ D.H, t*x = x*t) → x = 1)
  (conj : ∃ g, conjSub g D.U = D.opposite) (hd : Disjoint D.opposite D.U)
  (e : MulAut G) (hu : D.U.map e.toMonoidHom = D.U) (ht : D.H.map e.toMonoidHom = D.H)

include h sep abelian fixed conj hd hu ht

theorem map_opposite_of_cells (cells : D.Cells) : D.opposite.map e.toMonoidHom = D.opposite := by
  obtain ⟨g,hg⟩ := conj
  have he : D.opposite.map e.toMonoidHom = conjSub (e g) D.U := by
    rw [← hg,map_conjSub,hu]
  rw [he]
  apply D.unique_opposite_of_cells h sep abelian fixed cells (e g)
  · have hm := disjoint_map (f := e.toMonoidHom) e.injective hd
    rwa [hu,he] at hm
  rw [← he,← ht]
  exact (map_mono (D.H_normalizes_opposite h)).trans (le_normalizer_map _)

theorem map_opposite (gen : D.Generated) : D.opposite.map e.toMonoidHom = D.opposite :=
  D.map_opposite_of_cells h sep abelian fixed conj hd e hu ht (D.cells h gen)

end Datum
end GI.Geck.Bruhat
