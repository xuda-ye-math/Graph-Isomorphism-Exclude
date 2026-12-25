module

public import GITheory.Auxiliary.SingleExponential.Forest.Balance
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Ordered partitions of the original letters

Both required decompositions use nonempty domains. Their ordered
coordinates are arbitrary numberings of the actual subsets, so a caller
can use the input order on both the letters and the parts.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {H : Subgroup (Perm X)}

structure Domains (H : Subgroup (Perm X)) (I : Type) where
  block : I → Finset X
  positive : ∀ i, 0 < (block i).card
  separate : ∀ i j, i ≠ j → Disjoint (block i) (block j)
  cover : ∀ x, ∃ i, x ∈ block i
  independent : ∀ i, Independent H (block i)

namespace Domains

variable (D : Domains H I)

theorem full : Finset.univ.biUnion D.block = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨i,hx⟩ := D.cover x
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩

theorem sum : ∑ i, (D.block i).card = Fintype.card X := by
  have hd : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint D.block :=
    fun i _ j _ h => D.separate i j h
  rw [← Finset.card_biUnion hd,D.full,Finset.card_univ]

include D in
theorem count : Fintype.card I ≤ Fintype.card X := by
  rw [← D.sum]
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    using Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1) (g := fun i => (D.block i).card)
      (fun i _ => D.positive i)

variable (d e : Finset X)

def threeSets (i : Fin 3) := if i = 0 then d else if i = 1 then e else (d ∪ e)ᶜ

theorem three_size (hd : Fintype.card X ≤ 4*d.card) (hd' : 3*d.card ≤ Fintype.card X)
    (he : Fintype.card X ≤ 4*e.card) (he' : 3*e.card ≤ Fintype.card X)
    (ha : Disjoint d e) (i : Fin 3) :
    Fintype.card X ≤ 4*(threeSets d e i).card ∧ 2*(threeSets d e i).card ≤ Fintype.card X := by
  unfold threeSets
  split_ifs
  · omega
  · omega
  rw [Finset.card_compl,Finset.card_union_of_disjoint ha]
  omega

def three (hp : 0 < Fintype.card X) (hi : Independent H d) (hj : Independent H e)
    (ha : Disjoint d e) (hd : Fintype.card X ≤ 4*d.card) (hd' : 3*d.card ≤ Fintype.card X)
    (he : Fintype.card X ≤ 4*e.card) (he' : 3*e.card ≤ Fintype.card X) : Domains H (Fin 3) where
  block := threeSets d e
  positive i := by have := (three_size d e hd hd' he he' ha i).1; omega
  separate := by
    have hd' : Disjoint d (d ∪ e)ᶜ := Finset.disjoint_left.mpr (fun _ hx hy =>
      Finset.mem_compl.mp hy (Finset.mem_union_left _ hx))
    have he' : Disjoint e (d ∪ e)ᶜ := Finset.disjoint_left.mpr (fun _ hx hy =>
      Finset.mem_compl.mp hy (Finset.mem_union_right _ hx))
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | contradiction | exact ha | exact ha.symm | exact hd' | exact hd'.symm |
        exact he' | exact he'.symm
  cover x := by
    by_cases h : x ∈ d
    · exact ⟨0,h⟩
    by_cases h' : x ∈ e
    · exact ⟨1,h'⟩
    exact ⟨2,Finset.mem_compl.mpr (by simp [h,h'])⟩
  independent i := by
    fin_cases i
    · exact hi
    · exact hj
    exact (hi.union hj ha).compl

end Domains

namespace Pieces

variable (P : Pieces H)

def ordered (f : I ≃ P.sets) : Domains H I where
  block i := (f i).val
  positive i := Finset.card_pos.mpr (P.separate.nonempty _ (f i).property)
  separate i j h := P.separate.disjoint (f i).property (f j).property
    (fun e => h (f.injective (Subtype.ext e)))
  cover x := by
    have h : x ∈ P.sets.biUnion id := P.full.symm ▸ Finset.mem_univ x
    obtain ⟨d,hd,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,hi⟩ := f.surjective ⟨d,hd⟩
    exact ⟨i,by rw [hi]; exact hx⟩
  independent i := P.independent _ (f i).property

include P in
theorem narrow :
    ∃ k, ∃ D : Domains H (Fin k), ∀ i, 12 * (D.block i).card ≤ Fintype.card X := by
  let f := (Fintype.equivFin P.sets).symm
  exact ⟨_,P.ordered f,fun i => P.small _ (f i).property⟩

include P in
theorem three (hp : 0 < Fintype.card X) :
    ∃ D : Domains H (Fin 3), ∀ i,
      Fintype.card X ≤ 4*(D.block i).card ∧ 2*(D.block i).card ≤ Fintype.card X := by
  obtain ⟨d,e,hd,he,ha,h₁,h₂,h₃,h₄⟩ := P.balanced
  exact ⟨Domains.three d e hp (P.whole_independent hd) (P.whole_independent he) ha h₁ h₂ h₃ h₄,
    Domains.three_size d e h₁ h₂ h₃ h₄ ha⟩

end Pieces
end GI.Auxiliary.SingleExponential.Forest
