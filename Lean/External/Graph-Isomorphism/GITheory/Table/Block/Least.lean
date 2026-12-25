module

public import GITheory.Table.Block.Numbering
public import GITheory.Table.Block.Primitive

@[expose] public section

/-!
# Selecting a minimal nontrivial layer deterministically

Close each unequal pair under the generators and the equivalence rules.
Choose the first pair of minimum closure cardinality. Any nontrivial
invariant refinement would contain one of the tested seeds. Its closure
is contained in the selected relation and must have the same cardinality.
-/

namespace GI.Tables.Least

variable {G : Type} [Group G] {n : ℕ}
    (ρ : RightAction G (Fin n)) (gens : List G)
    (hg : listGroup gens = ⊤) (hn : 2 ≤ n)

def seeds (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter fun xy => decide (xy.1 ≠ xy.2)

theorem mem_seeds (x y : Fin n) : (x,y) ∈ seeds n ↔ x ≠ y := by simp [seeds]

theorem seeds_length : (seeds n).length ≤ n ^ 2 :=
  le_trans (List.length_filter_le _ _)
    ((List.length_product (List.finRange n) (List.finRange n)).trans
      (by simp [Nat.pow_two])).le

include hn in
theorem has_seed : seeds n ≠ [] := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, hn⟩
  have h : (x,y) ∈ seeds n := (mem_seeds _ _).mpr
    (fun e => Nat.zero_ne_one (congrArg Fin.val e))
  exact List.ne_nil_of_mem h

def close (p : Fin n × Fin n) := Blocks.close ρ (List.finRange n) gens {p}

def weight (p : Fin n × Fin n) := (close ρ gens p).card

include hn in
theorem found : ((seeds n).argmin (weight ρ gens)).isSome := by
  rw [Option.isSome_iff_ne_none, ne_eq, List.argmin_eq_none]
  exact has_seed hn

def seed := ((seeds n).argmin (weight ρ gens)).get (found ρ gens hn)

theorem best : seed ρ gens hn ∈ seeds n ∧
    ∀ a ∈ seeds n, weight ρ gens (seed ρ gens hn) ≤ weight ρ gens a := by
  have h := List.argmin_eq_some_iff.mp (Option.some_get (found ρ gens hn)).symm
  exact ⟨h.1, h.2.1⟩

def relation : Setoid (Fin n) :=
  Blocks.asSetoid ρ (List.finRange n) gens List.mem_finRange
    (Blocks.close_fixed _ _ _ {seed ρ gens hn})

instance : DecidableRel (relation ρ gens hn).r := fun x y =>
  inferInstanceAs (Decidable ((x,y) ∈ close ρ gens (seed ρ gens hn)))

include hg in
theorem invariant : ρ.Invariant (relation ρ gens hn) :=
  Blocks.asSetoid_invariant _ _ _ List.mem_finRange hg _

theorem nontrivial : ∃ x y, x ≠ y ∧ relation ρ gens hn x y := by
  let p := seed ρ gens hn
  exact ⟨p.1, p.2, (mem_seeds _ _).mp (best ρ gens hn).1,
    Blocks.close_contains ρ (List.finRange n) gens {p} (Finset.mem_singleton_self _)⟩

theorem decrease : BlockIndex.count (relation ρ gens hn) < n := by
  obtain ⟨x, y, hne, h⟩ := nontrivial ρ gens hn
  exact BlockIndex.decrease _ hne h

theorem positive : 1 ≤ BlockIndex.count (relation ρ gens hn) := by
  have hi := (BlockIndex.index (relation ρ gens hn) ⟨0, by omega⟩).isLt
  omega

def action := BlockIndex.action _ ρ (invariant ρ gens hg hn)

def layer : Layer ρ (action ρ gens hg hn) :=
  BlockIndex.layer _ ρ (invariant ρ gens hg hn)

theorem parent_eq (x y : Fin n) :
    (layer ρ gens hg hn).parent x = (layer ρ gens hg hn).parent y ↔ relation ρ gens hn x y :=
  BlockIndex.index_eq _ _ _

theorem minimal : (layer ρ gens hg hn).Minimal := by
  let S := relation ρ gens hn
  let p := seed ρ gens hn
  constructor
  · obtain ⟨x, y, hne, h⟩ := nontrivial ρ gens hn
    exact ⟨x, y, hne, (parent_eq _ _ _ _ _ _).mpr h⟩
  intro r hr hle
  by_cases h : ∀ x y, r x y → x = y
  · exact Or.inl h
  push Not at h
  obtain ⟨x, y, hxy, hne⟩ := h
  have href : Blocks.Refines (close ρ gens (x,y)) r := by
    apply Blocks.close_refines _ _ _ hr
    intro z hz
    rw [Finset.mem_singleton] at hz
    exact hz.symm ▸ hxy
  have hsub : close ρ gens (x,y) ⊆ close ρ gens p := fun z hz =>
    (parent_eq ρ gens hg hn _ _).mp (hle _ _ (href hz))
  have he := Finset.eq_of_subset_of_card_le hsub
    ((best ρ gens hn).2 (x,y) ((mem_seeds x y).mpr hne))
  right
  intro i j hij
  have hs : (i,j) ∈ close ρ gens p := (parent_eq _ _ _ _ _ _).mp hij
  exact @href (i,j) (he.symm ▸ hs)

theorem transitive (ht : ρ.Transitive) : (action ρ gens hg hn).Transitive :=
  BlockIndex.transitive _ _ _ ht

theorem primitive (ht : ρ.Transitive) (a : Fin (BlockIndex.count (relation ρ gens hn))) :
    ((layer ρ gens hg hn).children a).action.Primitive :=
  (layer ρ gens hg hn).primitive a ht (minimal ρ gens hg hn)

end GI.Tables.Least
