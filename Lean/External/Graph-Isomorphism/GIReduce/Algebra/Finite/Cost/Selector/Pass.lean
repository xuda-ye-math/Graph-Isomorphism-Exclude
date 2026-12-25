module

public import GIReduce.Algebra.Finite.Cost.Selector.Pairs

@[expose] public section

/-!
# One simultaneous closure pass on a list of pairs

A pass tests every pair of listed points for membership, reflexivity,
symmetry, transitivity and invariance under each letter. All tests
refer to the old list. The output has at most the square of the
point-list length.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Partition

open PermutationProgram

variable {G X : Type*} (xs : List X) (s : List G)

def accepts (l : List (X × X)) (z : X × X) : Plan G X Bool :=
  (has l z).bind fun old =>
  (same z.1 z.2).bind fun refl =>
  (has l (z.2,z.1)).bind fun symm =>
  (any (via l z) xs).bind fun trans =>
  (any (image l z) s).bind fun stable =>
    .done (old || refl || symm || trans || stable)

def pass (l : List (X × X)) : Plan G X (List (X × X)) :=
  (letters s).bind fun t => select (accepts xs t l) (xs ×ˢ xs)

def testUnits (b g k : ℕ) :=
  k*2 + (1 + (k*2 + (b*(k*2+k*2) + g*(1+(1+k*2)))))
def passUnits (b g : ℕ) := g + b*b*testUnits b (2*g) (b*b+1)

variable [Group G] [DecidableEq G] [DecidableEq X] [Fintype X] (ρ : RightAction G X)
    {b g : ℕ} (hb : xs.length ≤ b) (hg : s.length ≤ g)

include hb hg

theorem accepts_spec (l : List (X × X)) (hl : l.length ≤ b*b+1) (z : X × X) :
    Computes ρ (accepts xs (Sift.letters s) l z)
      (decide (z ∈ Blocks.pass ρ xs s l.toFinset))
      (testUnits b (2*g) (b*b+1)) := by
  refine (has_spec ρ l hl z).bind ?_
  refine (Computes.same ρ _ _).bind ?_
  refine (has_spec ρ l hl _).bind ?_
  refine ((any_spec xs (fun y _ => via_spec ρ l hl z y)).relax
    (Nat.mul_le_mul_right _ hb)).bind ?_
  have ht := (Sift.letters_length s).le.trans (Nat.mul_le_mul_left 2 hg)
  refine ((any_spec (Sift.letters s) (fun t _ => image_spec ρ l hl z t)).relax
    (Nat.mul_le_mul_right _ ht)).bind (b := 0) ?_
  refine (Computes.done ρ _).replace ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq,Blocks.mem_pass,or_assoc]

def applyPass (l : List (X × X)) :=
  (xs ×ˢ xs).filter fun z => decide (z ∈ Blocks.pass ρ xs s l.toFinset)

theorem pass_spec (l : List (X × X)) (hl : l.length ≤ b*b+1) :
    Computes ρ (pass xs s l) (applyPass xs s ρ l) (passUnits b g) := by
  refine ((letters_spec ρ s).relax hg).bind ?_
  refine (select_spec (accepts_spec xs s ρ hb hg l hl) _).relax (Nat.mul_le_mul_right _ ?_)
  rw [List.length_product]
  exact Nat.mul_le_mul hb hb

omit hg [DecidableEq G] in
theorem pass_length (l : List (X × X)) : (applyPass xs s ρ l).length ≤ b*b := by
  refine (List.filter_sublist.length_le).trans ?_
  rw [List.length_product]
  exact Nat.mul_le_mul hb hb

omit hb hg [DecidableEq G] in
theorem pass_set (hx : ∀ x, x ∈ xs) (l : List (X × X)) :
    (applyPass xs s ρ l).toFinset = Blocks.pass ρ xs s l.toFinset := by
  ext z
  rcases z with ⟨x,y⟩
  simp [applyPass,List.mem_product,hx]

end GI.FiniteAlgebra.Dispatch.Cost.Partition
