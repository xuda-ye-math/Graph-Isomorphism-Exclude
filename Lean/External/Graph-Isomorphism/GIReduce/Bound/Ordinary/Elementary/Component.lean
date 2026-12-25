module

public import GIReduce.Bound.Ordinary.Elementary.Support
public import GIReduce.Bound.Ordinary.Elementary.Quota

@[expose] public section

/-!
# A strictly smaller group for every participating type

The image on the full isotypic component is a section of any
supporting factor modulo the upper denominator. Its order times
the order of a simple constituent fits in the original projected
factor. This conclusion uses the support of a single type and
does not assume that the projected factors remain independent.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

private theorem lower_size {d : ℕ} {j : Internal d} (F : Ordinary.Frame j) (B : Slice j.base)
    (hb : j.cover.denominator ≤ B.group) (i : Fin F.m) :
    Nat.card (Slots.projected F B hb i) ≤ Nat.card (F.Part i) :=
  F.image_size _ _

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (a : q.Label F) (i : Fin F.m)

abbrev Piece : Submodule (ZMod (B.characteristic U)) q.entry.frame.V := Slots.piece (v := v) F B U q.entry.above i

abbrev Above := Slots.projected F U (q.entry.above.trans v.strict.le) i

abbrev Below := Slots.projected F B q.entry.above i

def read : q.Γ F →* q.Above F i :=
  (Slots.coordinate F U (q.entry.above.trans v.strict.le) i).comp (q.asKernel F)

theorem read_silent (g : q.Γ F) (hg : g ∈ (q.read F i).ker) (x : q.entry.frame.V)
    (hx : x ∈ q.Piece F i) :
    q.leaf.source.ambient.act g.val x = x :=
  Slots.coordinate_kills (v := v) F B U q.entry.above i (q.asKernel F g) hg x hx

variable (hi : Occurs q.leaf.source.ambient (q.Piece F i) a)
include hi

theorem image_section : IsSection (q.Above F i) (image a) :=
  hi.image_section (semisimple_normal q.leaf.simple (q.Γ F))
    (q.read F i) (q.read_silent F i)

theorem image_bound : Nat.card (image a) ≤ Nat.card (q.Above F i) := by
  obtain ⟨K,φ,hφ⟩ := q.image_section F a i hi
  exact (Nat.card_le_card_of_surjective φ hφ).trans K.card_le_card_group

theorem image_quota :
    B.characteristic U ^ degree a * Nat.card (image a) ≤ Nat.card (q.Below F i) := by
  have h := hi.bound
  have he : Nat.card (q.Piece F i) = B.characteristic U ^
      Module.finrank (ZMod (B.characteristic U)) (q.Piece F i) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod (B.characteristic U)),Nat.card_zmod]
  exact (Nat.mul_le_mul ((Nat.pow_le_pow_right v.prime.pos h).trans_eq he.symm)
    (q.image_bound F a i hi)).trans_eq (Slots.account (v := v) F B U q.entry.above i)

theorem image_strict : Nat.card (image a) < Nat.card (F.Part i) := by
  have hs : Nat.card (q.Below F i) ≤ Nat.card (F.Part i) :=
    lower_size F B q.entry.above i
  have ht := (q.image_quota F a i hi).trans hs
  have hp : 1 < B.characteristic U ^ degree a :=
    one_lt_pow₀ v.prime.one_lt (degree_pos a).ne'
  have : Finite (image a) := Finite.of_surjective _ (component a).left.rangeRestrict_surjective
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left Nat.card_pos hp) ht

end GI.Faithful.Ordinary.Elementary.Task
