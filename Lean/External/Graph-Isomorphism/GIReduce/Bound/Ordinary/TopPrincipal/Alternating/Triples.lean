module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.RosterCycles
public import GITheory.Group.Simple.Alternating.Pair
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
# Commutator tests from ordered triples

The commutators of pairs of three-cycles include the conjugacy class
of a nonidentity element. They therefore generate an alternating
group of degree at least five. The empty complement needs no tests.
-/

namespace GI.Vector.Coordinates.Alternating

open Equiv GI.Position.Batches.Mixed
open scoped commutatorElement

variable {X : Type} [Fintype X] [DecidableEq X]

abbrev Triple (X : Type) := X × X × X

abbrev Tests (X : Type) := Triple X × Triple X

def three (w : Triple X) := Roster.cycle w.1 w.2.1 w.2.2

omit [DecidableEq X] in
theorem test_count : Fintype.card (Tests X) = Fintype.card X ^ 6 := by
  simp only [Tests,Triple,Fintype.card_prod]
  ring

theorem three_covers {g : alternatingGroup X} (hg : g.val.IsThreeCycle) :
    ∃ w : Triple X, three w = g := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < g.val.support.card by rw [hg.card_support]; decide)
  have he := hg.eq_swap_mul_swap_iff_mem_support.mpr hx
  have h₁ := Perm.mem_support.mp hx
  have h₂ := Perm.mem_support.mp (Perm.apply_mem_support.mpr hx)
  have h₃ : x ≠ g.val (g.val x) := by
    intro hh
    apply hg.ne_one
    exact he.trans (by rw [← hh,swap_comm x (g.val x),swap_mul_self])
  refine ⟨(g.val x,x,g.val (g.val x)),?_⟩
  change Roster.cycle (g.val x) x (g.val (g.val x)) = g
  rw [Roster.cycle,dite_eq_left ⟨h₁,h₂.symm,h₃⟩]
  exact Subtype.ext ((congrArg (· * swap (g.val x) (g.val (g.val x)))
    (swap_comm (g.val x) x)).trans he.symm)

theorem three_conjugate {g : alternatingGroup X} (hg : g.val.IsThreeCycle)
    (u : alternatingGroup X) :
    (MulAut.conj u g).val.IsThreeCycle := by
  change (u.val * g.val * u.val⁻¹).cycleType = {3}
  rw [Perm.cycleType_conj,hg.cycleType]

theorem tests_generate (h : Nat.card X = 0 ∨ 5 ≤ Nat.card X)
    (K : Subgroup (alternatingGroup X))
    (hk : ∀ p : Tests X, ⁅three p.1,three p.2⁆ ∈ K) : K = ⊤ := by
  rcases h with h | h
  · apply top_unique
    intro g _
    have hg : g = 1 := by
      apply Subtype.ext
      ext x
      have : Nonempty X := ⟨x⟩
      exact (Nat.card_pos.ne' h).elim
    rw [hg]
    exact K.one_mem
  obtain ⟨a,b,ha,hb,hn,_⟩ := GI.Alternating.exists_perfect_pair h
  have hc : ⁅a,b⁆ ≠ 1 := fun he => hn (commutatorElement_eq_one_iff_mul_comm.mp he)
  have ht : Subgroup.normalClosure ({⁅a,b⁆} : Set (alternatingGroup X)) = ⊤ := by
    apply (alternatingGroup.normal_subgroup_eq_bot_or_eq_top h).resolve_left
    exact fun he => hc (Subgroup.normalClosure_eq_bot_iff.mp he rfl)
  apply top_unique
  rw [← ht,Subgroup.normalClosure,Subgroup.closure_le]
  intro g hg
  obtain ⟨_,rfl,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain ⟨u,rfl⟩ := isConj_iff.mp hc
  change MulAut.conj u ⁅a,b⁆ ∈ K
  obtain ⟨v,hv⟩ := three_covers (three_conjugate ha u)
  obtain ⟨w,hw⟩ := three_covers (three_conjugate hb u)
  rw [map_commutatorElement,← hv,← hw]
  exact hk (v,w)

end GI.Vector.Coordinates.Alternating
