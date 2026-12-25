module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Conjugation

@[expose] public section

/-!
# Positive groups and the torus

The torus preserves each root subgroup and is normal in the group
of representatives. Its product with the positive group is a subgroup.
-/

namespace GI.Geck.Bruhat.Datum

open Subgroup
open scoped Pointwise

variable {G ι : Type*} [Group G] (D : Datum G ι)

theorem X_le_U {i : ι} (hi : D.pos i) : D.X i ≤ D.U :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem X_le_opposite {i : ι} (hi : ¬ D.pos i) : D.X i ≤ D.opposite :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem X_le_rest {i : D.simple} {j : ι} (hj : D.pos j) (hne : j ≠ i) :
    D.X j ≤ D.rest i :=
  le_iSup_of_le j (le_iSup_of_le hj (le_iSup_of_le hne le_rfl))

theorem rest_le_U (i : D.simple) : D.rest i ≤ D.U :=
  iSup_le fun _ => iSup_le fun hj => iSup_le fun _ => D.X_le_U hj

variable (h : D.Laws)
include h

theorem N_normalizes_H : D.N ≤ normalizer D.H := by
  apply le_normalizer_iff.mpr
  intro n hn x hx
  let a : D.N := ⟨n,hn⟩
  let b : D.N := ⟨x,h.H_le hx⟩
  apply (h.kernel (a * b * a⁻¹)).mp
  rw [map_mul,map_mul,map_inv,(h.kernel b).mpr hx,mul_one,mul_inv_cancel]

theorem H_normalizes_X (i : ι) : D.H ≤ normalizer (D.X i) := by
  intro x hx
  let n : D.N := ⟨x,h.H_le hx⟩
  apply mem_normalizer_iff_map_conj_eq.mpr
  change conjSub n.val (D.X i) = _
  rw [h.action,(h.kernel n).mpr hx]
  rfl

theorem H_normalizes_U : D.H ≤ normalizer D.U := by
  intro x hx
  apply mem_normalizer_iff_map_conj_eq.mpr
  change conjSub x D.U = D.U
  simp only [U,conjSub_iSup,conjSub_eq_self (D.H_normalizes_X h _ hx)]

theorem H_normalizes_opposite : D.H ≤ normalizer D.opposite := by
  intro x hx
  apply mem_normalizer_iff_map_conj_eq.mpr
  change conjSub x D.opposite = D.opposite
  simp only [opposite,conjSub_iSup,conjSub_eq_self (D.H_normalizes_X h _ hx)]

theorem B_product : (D.B : Set G) = (D.U : Set G) * (D.H : Set G) :=
  coe_mul_of_right_le_normalizer_left _ _ (D.H_normalizes_U h)

theorem mem_B {x : G} : x ∈ D.B ↔ ∃ u ∈ D.U, ∃ t ∈ D.H, x = u*t := by
  change x ∈ (D.B : Set G) ↔ _
  rw [D.B_product h]
  exact ⟨fun ⟨u,hu,t,ht,he⟩ => ⟨u,hu,t,ht,he.symm⟩,fun ⟨u,hu,t,ht,he⟩ => ⟨u,hu,t,ht,he.symm⟩⟩

theorem B_normalizes_U : D.B ≤ normalizer D.U :=
  sup_le D.U.le_normalizer (D.H_normalizes_U h)

end GI.Geck.Bruhat.Datum
