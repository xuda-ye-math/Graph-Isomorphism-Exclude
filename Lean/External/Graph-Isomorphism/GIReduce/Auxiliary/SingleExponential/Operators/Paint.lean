module

public import GITheory.Auxiliary.SingleExponential.Operators.Row
public import GITheory.Table.Label.Frontier

@[expose] public section

/-!
# Ordering all bounded paint assignments

Pack the words in the supplied point order, with a unary length before
each word. Pad on the right by zero bits. Filtering all words of the
fixed width by the image of this embedding gives a duplicate-free order.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Operators.PaintOrder

open Coloring Tables.Label.Frontier

def bitmap {n : ℕ} (Y : Finset (Fin n)) : Bits := List.ofFn fun j => decide (j ∈ Y)

def words (n : ℕ) := (masks n).map bitmap

theorem complete (n : ℕ) (w : Bits) (hw : w.length = n) : w ∈ words n := by
  subst n
  let Y := Finset.univ.filter fun j : Fin w.length => w.get j = true
  refine List.mem_map.mpr ⟨Y,present Y,?_⟩
  simp [bitmap,Y]

theorem distinct (n : ℕ) : (words n).Nodup := by
  apply List.Nodup.map _ (Tables.Subset.choices_nodup (List.nodup_finRange n) n)
  intro Y Z he
  ext j
  simpa using congrFun (List.ofFn_injective he) j

variable {X : Type} [Fintype X] [DecidableEq X] (d : Tables.Subset.Domain X)

def raw (c : Paint X) : Bits := (d.points.map c).flatMap bit.list.put

def pack (c : Paint X) : Bits :=
  raw d c ++ List.replicate (4001 * Fintype.card X - (raw d c).length) false

def code (c : Tests X) := pack d c.val

private theorem full : d.points.toFinset = Finset.univ :=
  Finset.ext fun x => iff_of_true (List.mem_toFinset.mpr (d.full x)) (Finset.mem_univ _)

theorem length : d.points.length = Fintype.card X := by
  rw [← List.toFinset_card_of_nodup d.distinct, full, Finset.card_univ]

theorem raw_length (c : Paint X) : (raw d c).length = 2 * cost c + Fintype.card X := by
  rw [raw,List.length_flatMap,List.map_map,← List.sum_toFinset _ d.distinct,full]
  simp [cost,Finset.sum_add_distrib,Finset.mul_sum]

theorem pack_length (c : Paint X) : (pack d c).length = 4001 * Fintype.card X ↔
    cost c ≤ 2000 * Fintype.card X := by
  rw [pack,List.length_append,List.length_replicate,raw_length]
  omega

theorem injective : Function.Injective (code d) := by
  have read (c : Tests X) : bit.list.readMany (Fintype.card X) (code d c) =
      some (d.points.map c.val, List.replicate (4001 * Fintype.card X - (raw d c.val).length) false) :=
    (Codec.readMany_iff ..).mpr ⟨(List.length_map _).trans (length d),rfl⟩
  intro c e h
  have hc := read c
  rw [h, read e] at hc
  have he := congrArg Prod.fst (Option.some.inj hc)
  exact Subtype.ext (funext fun x => (List.map_inj_left.mp he x (d.full x)).symm)

open scoped Classical

def kept := (words (4001 * Fintype.card X)).filter fun w => decide (w ∈ Set.range (code d))

def tests :=
  ((kept d).attachWith (· ∈ Set.range (code d))
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)).map
      (Equiv.ofInjective (code d) (injective d)).symm

theorem coded : (tests d).map (code d) = kept d := by
  have e : code d ∘ (Equiv.ofInjective (code d) (injective d)).symm =
      (Subtype.val : Set.range (code d) → Bits) :=
    funext fun w => congrArg Subtype.val ((Equiv.ofInjective _ (injective d)).apply_symm_apply w)
  rw [tests,List.map_map,e,List.attachWith_map_subtype_val]

theorem nodup : (tests d).Nodup := by
  apply List.Nodup.of_map (code d)
  rw [coded]
  exact (distinct _).filter _

theorem member (c : Tests X) : c ∈ tests d := by
  rw [← List.mem_map_of_injective (injective d), coded, kept, List.mem_filter, decide_eq_true_eq]
  exact ⟨complete _ _ ((pack_length d c.val).mpr c.property), c, rfl⟩

end GI.Auxiliary.SingleExponential.Operators.PaintOrder
