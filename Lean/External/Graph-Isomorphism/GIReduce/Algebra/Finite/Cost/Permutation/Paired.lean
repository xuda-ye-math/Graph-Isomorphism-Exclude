module

public import GIReduce.Algebra.Finite.Cost.Permutation.Membership
public import GIReduce.Algebra.Finite.Cost.Duplex
public import GIReduce.Algebra.Finite.Additive

@[expose] public section

/-!
# Paired pullback with separate target and product actions

The target membership test precedes both product-action calls. Charge
both product chains on success, even though they use the same base.
-/

namespace GI.FiniteAlgebra.PermutationProgram

open Transport

variable {G H X Y : Type*}

theorem Computes.uses [Group G] [DecidableEq G] [DecidableEq X] {ρ : RightAction G X}
    {α : Type*} {z : Plan G X α} {x : α} {a : ℕ} (h : Computes ρ z x a) :
    Duplex.Uses (service ρ) z x a := ⟨h.run,h.bound⟩

abbrev PairReply (G H X Y : Type*) :=
  Duplex.Reply (Reply (G := H) (X := Y)) (Reply (G := G × H) (X := X ⊕ Y))

variable [Fintype X] [Fintype Y]

def paired [One G] [One H] (xs : List X) (ys : List Y) (ps : List (G × H)) (y : H) :
    Query (PairReply G H X Y) (Option (GeneratorCoset G)) :=
  (Duplex.left (member ys (Paired.imageList ps) y)).bind fun hit =>
  if hit then
    (Duplex.right (pointwise (ys.map Sum.inr) (xs.map Sum.inl) ps)).bind fun k =>
    (Duplex.right (recover (ys.map Sum.inr) (xs.map Sum.inl) ps (1,y))).bind fun z =>
      .done (some ⟨k.map Prod.fst,z.1⟩)
  else .done none

def pairedUnits (d e b c a : ℕ) :=
  memberUnits e c a +
    (pointwiseUnits (d+e) (c+b) a + recoverUnits (d+e) (c+b) a)

variable [Group G] [Group H] [DecidableEq G] [DecidableEq H] [DecidableEq X] [DecidableEq Y]
    (ρ : RightAction G X) (σ : RightAction H Y)

def pairService := Duplex.service (service σ) (service (Paired.action ρ σ))

theorem paired_spec (xs : List X) (ys : List Y) (ps : List (G × H)) (y : H) {b c a : ℕ}
    (hb : xs.length ≤ b) (hc : ys.length ≤ c) (ha : ps.length ≤ a) :
    Duplex.Uses (pairService ρ σ) (paired xs ys ps y) (pullElement ρ σ xs ys ps y)
      (pairedUnits (Fintype.card X) (Fintype.card Y) b c a) := by
  have hi : (Paired.imageList ps).length ≤ a := by simpa [Paired.imageList] using ha
  have hl : (ys.map (Sum.inr (α := X))).length + (xs.map (Sum.inl (β := Y))).length ≤ c+b := by
    simpa only [List.length_map] using Nat.add_le_add hc hb
  unfold paired pairService pairedUnits pullElement
  refine ((member_spec σ ys hc _ hi y).uses.left _).bind ?_
  split
  · rw [← Fintype.card_sum]
    refine ((pointwise_spec (Paired.action ρ σ) _ _ hl ps ha).uses.right _).bind ?_
    exact ((recover_spec (Paired.action ρ σ) _ _ hl ps ha (1,y)).uses.right (service σ)).thenRet
      (fun z => some (⟨Paired.kernelList ρ σ xs ys ps,z.1⟩ : GeneratorCoset G))
  · exact Duplex.Uses.ret _ _ _

end GI.FiniteAlgebra.PermutationProgram
