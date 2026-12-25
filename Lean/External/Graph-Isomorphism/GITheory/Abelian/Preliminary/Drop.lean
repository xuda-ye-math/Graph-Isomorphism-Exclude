module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GITheory.Abelian.Preliminary.Label
public import GITheory.Abelian.Heavy.Accept
public import GITheory.Group.Height.Section.Closure

@[expose] public section

/-!
# Potential after the exceptional preliminary branch

The mass comparison is strict on every residual quotient. Arbitrary
sections of these quotients therefore lose at least one in potential.
This applies to the ordinary child and to the equation descendants.
-/

namespace GI.Abelian.Preliminary

open GI.Height GI.Tasks GI.Simple

variable {I : Type*} [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal]

theorem peak_one (h : ∀ i, 2*mass (K i ⧸ E i) < mass (K i)) (i : I) :
    1 ≤ peak K := by
  have hm : 0 < mass (K i) := Nat.lt_of_le_of_lt (Nat.zero_le _) (h i)
  have hh : 1 ≤ height (K i) := by
    by_contra! hz
    have := (height.zero _).mp (show height (K i) = 0 by omega)
    rw [mass.zero] at hm
    omega
  have ht : (1 : ℝ) ≤ (mass (K i) : ℝ) := by exact_mod_cast hm
  refine le_trans ?_ (part_le K i)
  exact le_add_of_le_of_nonneg (Nat.one_le_cast.mpr hh)
    (Real.logb_nonneg (by norm_num) ht)

variable (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
include main estimates

theorem section_drop {H : Type} [Group H] [Finite H] (hh : Nontrivial H)
    (i : I) (half : 2*mass (K i ⧸ E i) < mass (K i))
    (hs : IsSection (K i ⧸ E i) H) :
    potential H ≤ peak K - 1 := by
  have hheight := (height.section_of_estimates main estimates hs).trans (height.quotient (E i))
  have hm := mass.of_section hs
  have h := potential.ratio hh hheight (a := 1) (by decide) (by omega)
  rw [Nat.cast_one,div_one] at h
  exact h.trans (sub_le_sub_right (part_le K i) 1)

theorem kernel_drop {J : Type*} [Fintype J]
    (L : J → Type) [∀ j, Group (L j)] [∀ j, Finite (L j)]
    (half : ∀ i, 2*mass (K i ⧸ E i) < mass (K i)) (i : I)
    (hs : ∀ j, Nontrivial (L j) → ∃ k, IsSection (K k ⧸ E k) (L j)) :
    peak L ≤ peak K - 1 := by
  refine peak_le L (sub_nonneg.mpr (peak_one half i)) ?_
  intro j hj
  obtain ⟨k,hk⟩ := hs j hj
  exact section_drop main estimates hj k (half k) hk

theorem exceptional {J : Type*} [Fintype J]
    (L : J → Type) [∀ j, Group (L j)] [∀ j, Finite (L j)]
    (half : ∀ i, 2*mass (K i ⧸ E i) < mass (K i)) (i : I)
    (hs : ∀ j, Nontrivial (L j) → ∃ k, IsSection (K k ⧸ E k) (L j))
    {x : Label} (hn : 0 ≤ x.potential) (hx : x.potential ≤ peak L) :
    Label.Step x (label K) := by
  have hd := hx.trans (kernel_drop main estimates L half i hs)
  refine ⟨hn,Or.inl ?_⟩
  change x.potential + 1/2^15 ≤ peak K
  linarith

end GI.Abelian.Preliminary
