module

public import GIReduce.Table.Fixed.Split.Scale

@[expose] public section

/-!
# A normal splitter using only a large perfect section search

First use upper generators and pairwise commutators. Then enumerate a
small section outright. Large abelian sections would also be enumerated
at their actual cost, but the traversal budget rules them out. Only a
large perfect section not split by the initial tests needs a new element.
-/

namespace GI.Tables.Fixed

open GI.Bound GI.ChiefStep

variable {d k : ℕ} {x : ImageTask d k}

namespace Node

variable (B U : Node x)

def commutes := (NormalList.commutators U.gens U.gens).all B.contains

theorem commutes_iff :
    B.commutes U ↔ IsMulCommutative (sectionGroup B.group U.group) := by
  rw [B.abelian_iff U, ← U.bracket, commutes, List.all_eq_true]
  exact ⟨fun h => Subgroup.normalClosure_le_normal
      (fun z hz => (B.contains_iff z).mp (h z hz)),
    fun h z hz => (B.contains_iff z).mpr (h (Subgroup.subset_normalClosure hz))⟩

abbrev decideCommutative : Decidable (IsMulCommutative (sectionGroup B.group U.group)) :=
  decidable_of_iff _ (B.commutes_iff U)

structure Hard : Prop where
  strict : B.group < U.group
  wide : SplitWork.threshold x < B.width U
  missed : B.find U U.seeds = none
  perfect : Group.IsPerfect (sectionGroup B.group U.group)

end Node

structure Search (d k : ℕ) where
  choose (x : ImageTask d k) (B U : Node x) (h : B.Hard U) : B.Atom U × ℕ

namespace Search

variable (I : Search d k) (r : Rates)

def rates (r : Rates) (k : ℕ) := supplement r (SplitWork.cost k r.operation)

def Priced :=
  ∀ x B U h, (I.choose x B U h).2 ≤ r.localPrice.work.eval (Scales.mk d).P x.N

def run (x : ImageTask d k) (B U : Node x) (h : B.group < U.group) : Verdict B U × ℕ :=
  let cost := U.baseFee r.operation
  match he : B.find U U.seeds with
  | some g => (B.split U h g (B.found U he), cost)
  | none =>
    if hm : B.width U ≤ SplitWork.threshold x then
      (B.exhaustive U h, cost + B.enumFee U r.operation)
    else
      letI := B.decideCommutative U
      if ha : IsMulCommutative (sectionGroup B.group U.group) then
        (B.exhaustive U h, cost + B.enumFee U r.operation)
      else
        let hp := (B.dichotomy U h.le he).resolve_left ha
        let a := I.choose x B U ⟨h, Nat.lt_of_not_ge hm, he, hp⟩
        (B.useAtom U h hp a.1, a.2 + cost)

def splitter : Splitter d k where
  ask := I.run r

theorem ask_price (hi : I.Priced r) (x : ImageTask d k) (B U : Node x) (h : B.group < U.group)
    (hel : B.EligibleAt U (SplitWork.threshold x)) :
    ((I.splitter r).ask x B U h).2 ≤ (rates r k).localPrice.work.eval (Scales.mk d).P x.N := by
  have hc := Monomial.plus_eval r.localPrice.work (SplitWork.cost k r.operation)
    (Scales.mk d).P_pos (le_trans (by decide) x.min_size)
  have hb := SplitWork.cheap_le x U r.operation
  apply le_trans _ hc
  change (I.run r x B U h).2 ≤ _
  unfold run
  split
  · exact hb.trans (Nat.le_add_left _ _)
  · split
    · rename_i hm
      exact (SplitWork.all_le x U B r.operation hm).trans (Nat.le_add_left _ _)
    · rename_i hm
      split
      · rename_i ha
        exact (hm (hel ha)).elim
      · exact Nat.add_le_add (hi _ _ _ _) hb


theorem priced (hi : I.Priced r) : (I.splitter r).Priced (rates r k) :=
  fun x B U h hel => I.ask_price r hi x B U h (fun ha => (hel ha).trans (SplitWork.fourth x))

end Search

end GI.Tables.Fixed
