module

public import GITheory.Group.Height.Outer.PSU.Normalize.Orbit
public import GITheory.Group.Height.Outer.PSU.Recognize.Root

@[expose] public section

/-!
# Simultaneous normalization of two opposite root groups

First fix the original root using conjugacy. The image of the
opposite root still lies outside the normalizer. A translation
in that normalizer then restores the opposite root as well.
-/

namespace GI.Height.OuterBudget.Unitary

open Subgroup Levi

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T] [Finite F]
    (q : SU ι F →* T) (hq : Function.Surjective q) (hk : q.ker ≤ center (SU ι F))
    {z δ : F} (hz : star z ≠ z) (hd : δ ≠ 0) (hs : star δ = -δ)

include hq hk hz in
theorem opposite_orbit (b : MulAut T) (hb : (root q).map b.toMonoidHom = root q) :
    let A := turn (root q) (q (weyl ι δ hd hs))
    ∃ t : T, t ∈ normalizer (root q) ∧ A.map b.toMonoidHom = turn A t := by
  let w := q (weyl ι δ hd hs)
  obtain ⟨g,hg⟩ := root_conjugate q hq hk hz (b * MulAut.conj w)
  have he : (turn (root q) w).map b.toMonoidHom = turn (root q) (q g) := by
    rw [turn, Subgroup.map_map]
    exact hg
  have hu : (g.val (e ι F)).1 ≠ 0 := by
    intro h
    have hn := he.le.trans (perpendicular q h)
    exact opposite_transverse q hd hs hk hz (turn_preserved _ b hb _ hn)
  obtain ⟨t,ht,hg'⟩ := orbit q hd hs hu
  exact ⟨t,ht,he.trans hg'⟩

include hq hk hz in
theorem normalize_roots (a : MulAut T) :
    ∃ t : T, let b := MulAut.conj t * a
      (root q).map b.toMonoidHom = root q ∧
      ((root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom).map b.toMonoidHom =
        (root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom := by
  obtain ⟨g,hg⟩ := root_conjugate q hq hk hz a
  let b := MulAut.conj (q g)⁻¹ * a
  have hb : (root q).map b.toMonoidHom = root q := by
    rw [turn_after, hg]
    exact turn_cancel _ _
  obtain ⟨t,ht,h⟩ := opposite_orbit q hq hk hz hd hs b hb
  refine ⟨t⁻¹ * (q g)⁻¹, ?_⟩
  dsimp only
  rw [map_mul, mul_assoc]
  constructor
  · rw [turn_after, hb]
    exact mem_normalizer_iff_map_conj_eq.mp ((normalizer (root q : Set T)).inv_mem ht)
  rw [turn_after, h]
  exact turn_cancel _ _

end GI.Height.OuterBudget.Unitary
