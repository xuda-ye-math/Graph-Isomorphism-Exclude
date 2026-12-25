module

public import GITheory.Group.Simple.Alternating.FixedPoint

@[expose] public section

/-!
# Isomorphisms carry natural point stabilizers to point stabilizers

The image of a point stabilizer has the size and simplicity of the
alternating group on one fewer letter. It contains a three-cycle by
the centralizer calculation. The fixed point criterion places it
inside a point stabilizer, and equality follows by counting.
-/

namespace GI.Alternating

open Equiv MulAction

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem separates (hx : 4 ≤ Nat.card X) {x y : X} (hne : x ≠ y) :
    ∃ g : alternatingGroup X, g.val.IsThreeCycle ∧ g.val x = x ∧ g.val y ≠ y := by
  let s := (Finset.univ.erase x).erase y
  have hs : 1 < s.card := by
    have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [Nat.card_eq_fintype_card] at hx
    rw [show s = _ from rfl, Finset.card_erase_of_mem hy,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hs
  obtain ⟨hay, ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨hby, hb⟩ := Finset.mem_erase.mp hb
  have hax := (Finset.mem_erase.mp ha).1
  have hbx := (Finset.mem_erase.mp hb).1
  have hg := Perm.isThreeCycle_swap_mul_swap_same hay.symm hby.symm hab
  refine ⟨⟨_, hg.mem_alternatingGroup⟩, hg, ?_, ?_⟩
  · simp [swap_apply_def, hne, hax.symm, hbx.symm]
  · simp [swap_apply_def, hby, hab.symm]

theorem point_order (hx : 4 ≤ Nat.card X) (x : X) :
    2 * Nat.card (stabilizer (alternatingGroup X) x) = (Nat.card X - 1).factorial := by
  have : Nontrivial (Fin (Nat.card X - 1)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  rw [Nat.card_congr (stabilizerEquiv x).toEquiv, two_mul_nat_card_alternatingGroup,
    Nat.card_perm, Nat.card_fin]

theorem point_size (hx : 4 ≤ Nat.card X) (x : X) :
    (Nat.card X - 2).factorial < Nat.card (stabilizer (alternatingGroup X) x) ∧
    Nat.card (stabilizer (alternatingGroup X) x) < Nat.card (alternatingGroup X) := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · apply (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp
    rw [point_order hx x, show Nat.card X - 1 = Nat.card X - 2 + 1 by omega, Nat.factorial_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
  · apply (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp
    rw [point_order hx x, two_mul_nat_card_alternatingGroup, Nat.card_perm]
    exact (Nat.factorial_lt (by omega)).mpr (by omega)

theorem point_simple (hx : 6 ≤ Nat.card X) (x : X) :
    IsSimpleGroup (stabilizer (alternatingGroup X) x) := by
  have := alternatingGroup.isSimpleGroup
    (show 5 ≤ Nat.card (Fin (Nat.card X - 1)) by rw [Nat.card_fin]; omega)
  exact (stabilizerEquiv x).isSimpleGroup

theorem map_stabilizer (hx : 7 ≤ Nat.card X) (hxy : Nat.card X = Nat.card Y)
    (e : alternatingGroup X ≃* alternatingGroup Y) (x : X) :
    ∃ y : Y, (stabilizer (alternatingGroup X) x).map e.toMonoidHom =
      stabilizer (alternatingGroup Y) y := by
  let A := stabilizer (alternatingGroup X) x
  let f := (alternatingGroup Y).subtype.comp e.toMonoidHom
  let H := A.map f
  have h4 : 4 ≤ Nat.card X := by omega
  have hf : Function.Injective f := (alternatingGroup Y).subtype_injective.comp e.injective
  let k := A.equivMapOfInjective f hf
  have : IsSimpleGroup A := point_simple (by omega) x
  have : IsSimpleGroup H := k.symm.isSimpleGroup
  have hk : Nat.card A = Nat.card H := Nat.card_congr k.toEquiv
  have hlarge : (Nat.card Y - 2).factorial < Nat.card H := by
    rw [← hxy, ← hk]
    exact (point_size h4 x).1
  have hsmall : Nat.card H < Nat.card (alternatingGroup Y) := by
    rw [← hk, ← Nat.card_congr e.toEquiv]
    exact (point_size h4 x).2
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z, hz⟩ := exists_ne x
  obtain ⟨g, hg, hgx, _⟩ := separates h4 hz.symm
  obtain ⟨y, hy⟩ := fixed_point H (by omega) hlarge hsmall
    ⟨(e g).val, ⟨g, hgx, rfl⟩, map_threeCycle hx hxy e g hg⟩
  refine ⟨y, Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hy _ ⟨a, ha, rfl⟩
  · have he : Nat.card (A.map e.toMonoidHom) = Nat.card A := (Nat.card_congr (e.subgroupMap A).toEquiv).symm
    change _ ≤ Nat.card (A.map e.toMonoidHom)
    rw [he]
    have h1 := point_order h4 x
    have h2 := point_order (show 4 ≤ Nat.card Y by omega) y
    rw [← hxy] at h2
    exact Nat.le_of_mul_le_mul_left (h2.trans h1.symm).le (by decide)

end GI.Alternating
