module

public import Mathlib.Data.Fintype.Lattice
public import GITheory.Group.Simple.Alternating.Support.Index
public import GITheory.Group.Simple.Alternating.Support.Majority

@[expose] public section

/-!
# Removing disjoint missing five-letter groups

A maximum packing of missing five-letter groups leaves a set on which
all three-cycles belong to the subgroup, provided at least five letters
remain. The packing is used only in the proof of the size estimate.
-/

namespace GI.Simple.Support

open GI.Alternating Equiv

variable {X : Type*} [Fintype X] [DecidableEq X] (U : Subgroup (alternatingGroup X))

theorem remainder : ∃ R : Finset X, Rᶜ.card ≤ 5 * Nat.clog 2 U.index ∧
    ∀ s ⊆ R, s.card = 5 → onLetters s ≤ U := by
  classical
  have : Nonempty {S : Finset (Finset X) // Packing U S} := ⟨∅,by simp [Packing]⟩
  obtain ⟨⟨S,hS⟩,hmax⟩ := Finite.exists_max
    (fun s : {S : Finset (Finset X) // Packing U S} => s.val.card)
  refine ⟨(S.biUnion id)ᶜ,?_,?_⟩
  · rw [compl_compl,Finset.card_biUnion hS.1]
    simp only [id_eq]
    rw [Finset.sum_congr rfl
      (g := fun _ => 5) (fun i hi => (hS.2 i hi).1),Finset.sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _
      ((Nat.le_log_of_pow_le (by decide) (Packing.index U hS)).trans (Nat.log_le_clog _ _))
  intro s hs hc
  have hd (j : Finset X) (hj : j ∈ S) : Disjoint s j := by
    apply Finset.disjoint_left.mpr
    intro a ha hm
    exact Finset.mem_compl.mp (hs ha) (Finset.mem_biUnion.mpr ⟨j,hj,hm⟩)
  have hn : s ∉ S := by
    intro h
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    exact Finset.disjoint_left.mp (hd s h) ha ha
  by_contra he
  have hp : Packing U (insert s S) := by
    constructor
    · rw [Finset.coe_insert]
      exact hS.1.insert fun j hj _ => hd j hj
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨hc,he⟩
    exact hS.2 i hi
  have hm : (insert s S).card ≤ S.card := hmax ⟨_,hp⟩
  rw [Finset.card_insert_of_notMem hn] at hm
  omega

theorem full_triples {R : Finset X} (hR : 5 ≤ R.card)
    (hc : ∀ s ⊆ R, s.card = 5 → onLetters s ≤ U) {x y z : X}
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : triple U x y z := by
  have hsub : ({y,x,z} : Finset X) ⊆ R := by
    simp [Finset.insert_subset_iff,hx,hy,hz]
  have hcard : ({y,x,z} : Finset X).card ≤ 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.symm,hyz]),
      Finset.card_insert_of_notMem (by simp [hxz]),Finset.card_singleton]
    decide
  obtain ⟨s,hs,hle,he⟩ := Finset.exists_subsuperset_card_eq hsub hcard hR
  let g : alternatingGroup X :=
    ⟨_,(Perm.isThreeCycle_swap_mul_swap_same hxy hxz hyz).mem_alternatingGroup⟩
  refine ⟨hxy,hxz,hyz,g,hc s hle he ?_,rfl⟩
  apply mem_onLetters.mpr
  change (swap x y * swap x z).support ⊆ s
  rw [swap_comm x y,Perm.support_swap_mul_swap (by simp [hxy.symm,hyz,hxz])]
  exact hs

end GI.Simple.Support
