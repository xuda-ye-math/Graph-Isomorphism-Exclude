module

public import GITheory.Group.Simple.Alternating.Transport

@[expose] public section

/-!
# Natural automorphisms of alternating groups

An isomorphism in degree at least seven identifies the point
stabilizers. Distinct points have different stabilizers. Conjugating
the stabilizers now shows that the recovered bijection intertwines
every group element. This proves both existence and uniqueness of
the natural relabeling.
-/

namespace GI.Alternating

open Equiv MulAction

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Corresponds (e : alternatingGroup X ≃* alternatingGroup Y) (x : X) (y : Y) : Prop :=
  ∀ g : alternatingGroup X, g.val x = x ↔ (e g).val y = y

theorem exists_corresponding (hx : 7 ≤ Nat.card X) (hxy : Nat.card X = Nat.card Y)
    (e : alternatingGroup X ≃* alternatingGroup Y) (x : X) :
    ∃ y, Corresponds e x y := by
  obtain ⟨y, he⟩ := map_stabilizer hx hxy e x
  refine ⟨y, ?_⟩
  intro g
  change g ∈ stabilizer (alternatingGroup X) x ↔ e g ∈ stabilizer (alternatingGroup Y) y
  rw [← he, Subgroup.mem_map_equiv, e.symm_apply_apply]

theorem fixed_conjugate (x : X) (a b : alternatingGroup X) :
    (a⁻¹ * b * a).val x = x ↔ b.val (a.val x) = a.val x :=
  a.val.symm_apply_eq

namespace Corresponds

variable {e : alternatingGroup X ≃* alternatingGroup Y} {x x' : X} {y y' : Y}

theorem unique_left (h : Corresponds e x y) (h' : Corresponds e x' y)
    (hx : 4 ≤ Nat.card X) : x = x' := by
  by_contra hne
  obtain ⟨g, _, hg, hne'⟩ := separates hx hne
  exact hne' ((h' g).mpr ((h g).mp hg))

theorem unique_right (h : Corresponds e x y) (h' : Corresponds e x y')
    (hy : 4 ≤ Nat.card Y) : y = y' := by
  by_contra hne
  obtain ⟨g, _, hg, hne'⟩ := separates hy hne
  obtain ⟨a, rfl⟩ := e.surjective g
  exact hne' ((h' a).mp ((h a).mpr hg))

theorem translate (h : Corresponds e x y) (g : alternatingGroup X) :
    Corresponds e (g.val x) ((e g).val y) := by
  intro a
  rw [← fixed_conjugate, h, map_mul, map_mul, map_inv, fixed_conjugate]

end Corresponds

theorem of_relabel (f : X ≃ Y) (x : X) : Corresponds f.altCongrHom x (f x) := by
  intro g
  rw [Equiv.altCongrHom_apply_coe, Equiv.permCongr_apply, f.symm_apply_apply, f.apply_eq_iff_eq]

theorem relabel_unique (hy : 4 ≤ Nat.card Y) {f g : X ≃ Y}
    (he : f.altCongrHom = g.altCongrHom) : f = g := by
  ext x
  exact (of_relabel f x).unique_right (he.symm ▸ of_relabel g x) hy

theorem natural (hx : 7 ≤ Nat.card X) (hxy : Nat.card X = Nat.card Y)
    (e : alternatingGroup X ≃* alternatingGroup Y) :
    ∃! f : X ≃ Y, f.altCongrHom = e := by
  choose u hu using exists_corresponding hx hxy e
  have hinj : Function.Injective u := by
    intro x x' he
    exact (hu x).unique_left (he.symm ▸ hu x') (by omega)
  let f := Equiv.ofBijective u ((Nat.bijective_iff_injective_and_card u).mpr ⟨hinj, hxy⟩)
  have hf : f.altCongrHom = e := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [Equiv.altCongrHom_apply_coe, Equiv.permCongr_apply, f.symm_apply_apply]
    exact (hu (g.val x)).unique_right ((hu x).translate g) (by omega)
  exact ⟨f, hf, fun g hg => relabel_unique (by omega) (hg.trans hf.symm)⟩

theorem same_degree (hx : 3 ≤ Nat.card X) (hy : 3 ≤ Nat.card Y)
    (e : alternatingGroup X ≃* alternatingGroup Y) : Nat.card X = Nat.card Y := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have he := congrArg (2 * ·) (Nat.card_congr e.toEquiv)
  rw [two_mul_nat_card_alternatingGroup, two_mul_nat_card_alternatingGroup,
    Nat.card_perm, Nat.card_perm] at he
  exact le_antisymm (not_lt.mp (fun h => ((Nat.factorial_lt (by omega)).mpr h).ne he.symm))
    (not_lt.mp (fun h => ((Nat.factorial_lt (by omega)).mpr h).ne he))

theorem conjugation_eq (f : Perm X) :
    (MulAut.conjNormal f : MulAut (alternatingGroup X)) = f.altCongrHom := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  rw [MulAut.conjNormal_apply, Equiv.altCongrHom_apply_coe]
  rfl

theorem natural_automorphism (hx : 7 ≤ Nat.card X) (e : MulAut (alternatingGroup X)) :
    ∃! f : Perm X, MulAut.conjNormal f = e := by
  simp only [conjugation_eq]
  exact natural hx rfl e

theorem conjugation_bijective (hx : 7 ≤ Nat.card X) :
    Function.Bijective (MulAut.conjNormal (H := alternatingGroup X)) := by
  refine ⟨?_, fun e => (natural_automorphism hx e).exists⟩
  intro f g h
  rw [conjugation_eq, conjugation_eq] at h
  exact relabel_unique (by omega) h

end GI.Alternating
