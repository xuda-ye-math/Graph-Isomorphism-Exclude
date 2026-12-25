module

public import GIReduce.Vector.Homogeneous.Quartic.System.Decision
public import GIReduce.Vector.Homogeneous.Quartic.System.Labels

@[expose] public section

/-!
# Ordered primitive grouping of the isotypic labels

The list of labels and the generator list fix the computation. The
partition is computed by invariant equivalence closure, and the first
occurrence of each resulting class fixes the block numbering.
-/

namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K B : Subgroup G} [B.Normal]

section

variable {X : Type} (r : Setoid X) [DecidableRel r.r]
    (xs : List X) (hx : ∀ x, x ∈ xs)

def quotientList : List (Quotient r) := (xs.map (Quotient.mk r)).dedup

include hx in
theorem quotientList_full (x : Quotient r) : x ∈ quotientList r xs := by
  induction x using Quotient.inductionOn with
  | _ x => exact List.mem_dedup.mpr (List.mem_map_of_mem (hx x))

def numbering : Quotient r ≃ Fin (quotientList r xs).length where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem (quotientList_full r xs hx x)⟩
  invFun := (quotientList r xs).get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf (List.nodup_dedup _) i)

end

structure Labels (ρ : LinearRight F G V) (B : Subgroup G) where
  points : List (Types.Index ρ B)
  covers : ∀ x, x ∈ points
  distinct : points.Nodup
  generators : List G
  generates : listGroup generators = ⊤

namespace Labels

variable [DecidableEq (Types.Index ρ B)] [Nontrivial (Types.Index ρ B)]
    (L : Labels ρ B)

@[instance_reducible] def finite : Fintype (Types.Index ρ B) :=
  Fintype.ofList L.points L.covers

def relation : Setoid (Types.Index ρ B) :=
  letI := L.finite
  Blocks.partition (Types.action ρ B) L.points L.generators L.covers

@[instance_reducible] def relationDec {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (σ : RightAction G X) (xs : List X) (s : List G) (hx : ∀ x, x ∈ xs) :
    DecidableRel (Blocks.partition σ xs s hx).r :=
  fun x y => inferInstanceAs (Decidable ((x,y) ∈ Blocks.search σ xs s))

instance decidable : DecidableRel L.relation.r :=
  letI := L.finite
  relationDec (Types.action ρ B) L.points L.generators L.covers

theorem maximal : (Types.action ρ B).MaximalPartition L.relation :=
  letI := L.finite
  Blocks.search_maximal _ _ _ L.covers L.generates

def count := (quotientList L.relation L.points).length

def blocks : Grouping ρ B (Fin L.count) :=
  (Grouping.grouped L.maximal.invariant).rename (numbering L.relation L.points L.covers)

theorem many : 2 ≤ L.count := by
  let _ := L.finite
  have h := L.maximal.card.1
  rwa [Nat.card_congr (numbering L.relation L.points L.covers), Nat.card_fin] at h

theorem count_le : L.count ≤ L.points.length := by
  unfold count quotientList
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_map]

variable [Finite V] (h : B ≤ K)

noncomputable def branch (D : Model ρ K) : Branch ρ K where
  b := L.count
  many := L.many
  system := L.blocks.system h
  primitive := Grouping.primitive_rename _ _ (L.maximal.primitive
    (Grouping.label_transitive D h))

end Labels
end GI.Vector.Homogeneous.Split
