module

public import GITheory.LogSquared.Exceptional.Hall

@[expose] public section

/-!
# The normalizer of the torus is the group of representatives
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

variable {G ι : Type*} [Group G] (D : Datum G ι) (h : D.Laws)
    (fixed : ∀ x ∈ D.U, (∀ t ∈ D.H, t*x = x*t) → x = 1)
    (cop : Nat.Coprime (Nat.card D.U) (Nat.card D.H))
include h fixed cop

theorem borel_torus {g : G} (hg : g ∈ D.B)
    (hn : g ∈ normalizer (D.H : Set G)) : g ∈ D.H := by
  obtain ⟨u,hu,t,ht,rfl⟩ := (D.mem_B h).mp hg
  have hm : u ∈ normalizer (D.H : Set G) := by
    simpa using (normalizer (D.H : Set G)).mul_mem hn
      (D.H.le_normalizer (D.H.inv_mem ht))
  have he : u = 1 := by
    apply fixed u hu
    intro a ha
    have hx := D.U.mul_mem (D.U.inv_mem hu)
      (le_normalizer_iff.mp (D.H_normalizes_U h) a ha u hu)
    have hy := D.H.mul_mem (le_normalizer_iff.mp
      (le_refl (normalizer (D.H : Set G))) _ ((normalizer _).inv_mem hm) a ha)
      (D.H.inv_mem ha)
    rw [inv_inv] at hy
    simp only [mul_assoc] at hx hy
    have he := disjoint_def.mp (disjoint_of_coprime_natCard cop) hx hy
    rw [← mul_assoc a u,inv_mul_eq_one] at he
    exact mul_inv_eq_iff_eq_mul.mp he.symm
  rwa [he,one_mul]

variable [Finite G] [IsMulCommutative D.H] (sep : D.Separated) (cells : D.Cells)
include sep cells

theorem torus_normalizer : normalizer (D.H : Set G) = D.N := by
  refine le_antisymm ?_ (D.N_normalizes_H h)
  intro g hg
  obtain ⟨u,hu,n,hn,v,hv,rfl⟩ := cells g
  have hp : Nat.Coprime (Nat.card D.H) (D.H.relIndex D.B) := by
    have hx := complement_hall (D.H_normalizes_U h) (D.normalizer_U_of_cells h sep cells) cop
    dsimp only at hx
    rw [Nat.card_congr (subgroupOfEquivOfLe (D.H_normalizes_U h)).toEquiv,
      D.normalizer_U_of_cells h sep cells] at hx
    exact hx
  let C := D.B ⊓ conjSub n D.B
  have hhb : D.H ≤ D.B := le_sup_right
  have hh : D.H ≤ C := le_inf hhb (by
    have he := conjSub_mono n hhb
    rwa [conjSub_eq_self (D.N_normalizes_H h hn)] at he)
  have ub : u ∈ D.B := (show D.U ≤ D.B from le_sup_left) hu
  have vb : v ∈ D.B := (show D.U ≤ D.B from le_sup_left) hv
  have hy : conjSub u⁻¹ D.H ≤ C := by
    refine le_inf ((conjSub_mono _ hhb).trans
      (conjSub_eq_self (D.B.le_normalizer (D.B.inv_mem ub))).le) ?_
    have e : conjSub u⁻¹ D.H = conjSub n (conjSub v D.H) := by
      rw [← conjSub_mul,← conjSub_eq_self hg,← conjSub_mul]
      rw [mul_assoc u n v,inv_mul_cancel_left,conjSub_eq_self (show u*(n*v) ∈
        normalizer (D.H : Set G) by rwa [← mul_assoc])]
    rw [e]
    exact conjSub_mono _ ((conjSub_mono _ hhb).trans (conjSub_eq_self (D.B.le_normalizer vb)).le)
  obtain ⟨c,hc,ht⟩ := hall_inside hh (show C ≤ D.B from inf_le_left) hp _ hy
  have ht' := borel_torus D h fixed cop (D.B.mul_mem hc.1 (D.B.inv_mem ub)) ht
  have huc : u ∈ C := by simpa using C.inv_mem (C.mul_mem (C.inv_mem hc) (hh ht'))
  have he : n⁻¹*(u*n*v) ∈ D.H := by
    apply borel_torus D h fixed cop
    · rw [← mul_assoc,← mul_assoc]
      exact D.B.mul_mem (mem_conjSub.mp huc.2) vb
    exact (normalizer (D.H : Set G)).mul_mem ((normalizer _).inv_mem (D.N_normalizes_H h hn)) hg
  simpa using D.N.mul_mem hn (h.H_le he)

end GI.LogSquared.Exceptional
end

