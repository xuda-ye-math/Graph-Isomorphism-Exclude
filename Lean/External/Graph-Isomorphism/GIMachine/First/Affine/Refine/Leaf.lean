module

public import GIMachine.First.Affine.Data

@[expose] public section

/-!
# Recovering a chief series in order from individual intervals

The orders of consecutive endpoints strictly increase. At a split one
comparison with the intermediate order chooses the part containing an
index. A leaf contributes its upper generators exactly when the index
equals its lower order. Indexing by order allows all paths to be
computed independently within the polynomial bound on the radical.
-/

noncomputable section

namespace GI.RAM.First.Affine.Refine

open GI.Tables.Fixed
open GI.Faithful (Perm)

variable {d k : ℕ} {x : ImageTask d k} {B U : Node x}

def emit (B U : Node x) (i : ℕ) : List (List (Perm x.b)) :=
  if i = Nat.card B.group then [visible U] else []

def leaf : {B U : Node x} → Prefix B U → ℕ → List (List (Perm x.b))
  | B, U, .one _, i => emit B U i
  | _, _, .join (V := M) low high, i =>
    if i < Nat.card M.group then leaf low i else leaf high i

private theorem once {α : Type} (a : α) (l : List ℕ) (j : ℕ) (hd : l.Nodup) (hj : j ∈ l) :
    l.flatMap (fun i => if i = j then [a] else []) = [a] := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hne, nd⟩ := List.nodup_cons.mp hd
    rw [List.flatMap_cons]
    by_cases eq : i = j
    · subst i
      have he : l.flatMap (fun n => if n = j then [a] else []) = [] :=
        List.flatMap_eq_nil_iff.mpr (fun n hn => ite_eq_right (by rintro rfl; contradiction))
      rw [ite_eq_left rfl, he, List.append_nil]
    · rw [ite_eq_right eq, List.nil_append, ih nd ((List.mem_cons.mp hj).resolve_left
        (Ne.symm eq))]

theorem leaf_order (T : Prefix B U) (s n : ℕ)
    (hs : s ≤ Nat.card B.group) (hn : Nat.card U.group ≤ s+n) :
    (List.range' s n).flatMap (leaf T) = chain T := by
  induction T generalizing s n with
  | @one B U h =>
    exact once (visible U) _ (Nat.card B.group) (List.nodup_range' 1)
      (List.mem_range'_1.mpr ⟨hs, (Subgroup.card_lt_of_lt h.strict).trans_le hn⟩)
  | @join B M U low high il ih =>
    let m := Nat.card M.group - s
    have a := Subgroup.card_lt_of_lt low.strict
    have b := Subgroup.card_lt_of_lt high.strict
    have em : s + m = Nat.card M.group := by dsimp [m]; omega
    have en : m + (n - m) = n := by omega
    have h₁ : (List.range' s m).flatMap (leaf (.join low high)) = chain low := by
      rw [← il s m hs em.ge]
      refine List.flatMap_congr fun i hi => ?_
      rw [leaf, ite_eq_left ((List.mem_range'_1.mp hi).2.trans_eq em)]
    have h₂ : (List.range' (s+m) (n-m)).flatMap (leaf (.join low high)) = chain high := by
      rw [← ih (s+m) (n-m) em.le (by omega)]
      refine List.flatMap_congr fun i hi => ?_
      rw [leaf, ite_eq_right (Nat.not_lt.mpr (em.ge.trans (List.mem_range'_1.mp hi).1))]
    conv_lhs => rw [← en, ← List.range'_append_1, List.flatMap_append]
    rw [h₁, h₂, chain]

theorem leaves (T : Prefix B U) (n : ℕ) (hn : Nat.card U.group ≤ n) :
    (List.ofFn (fun i : Fin n => leaf T i.val)).flatten = chain T := by
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [List.ofFn_eq_map, ← List.flatMap_def, ← leaf_order T 0 n (Nat.zero_le _)
    (by simpa using hn), ← List.range_eq_range', ← e, List.flatMap_map]

end GI.RAM.First.Affine.Refine
