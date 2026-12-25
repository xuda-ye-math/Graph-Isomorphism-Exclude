module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.EdgeArc

@[expose] public section

/-!
# Displayed parent table of the breadth-first search

Render the parent pointers, reachability and last-edge tests.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components

noncomputable section

section PureParent

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual)

omit [DecidableEq G] in
/-- Encode `Option (Vertex q.P q.R)` as `0` for `none` and `idx + 1` for `some v`. -/
def encOptVertex : Option (Vertex q.P q.R) → ℕ
  | none => 0
  | some v => ((qVNum q).symm v).val + 1

omit [DecidableEq G] in
theorem encOptVertex_eq_zero (o : Option (Vertex q.P q.R)) :
    encOptVertex q o = 0 ↔ o = none := by
  cases o <;> simp [encOptVertex]

omit [DecidableEq G] in
theorem encOptVertex_ne_zero (o : Option (Vertex q.P q.R)) :
    ¬ encOptVertex q o = 0 ↔ o.isSome = true := by
  cases o <;> simp [encOptVertex]

omit [DecidableEq G] in
theorem encOptVertex_le (o : Option (Vertex q.P q.R)) : encOptVertex q o ≤ qVCount q := by
  cases o with
  | none => exact Nat.zero_le _
  | some v => exact Nat.succ_le_of_lt ((qVNum q).symm v).isLt

open scoped Classical in
/-- Parent of the numbered vertex `j` at layer `n` of the search from `u`. -/
def bfsPar (n : ℕ) (u j : Fin (qVCount q)) : Option (Vertex q.P q.R) :=
  bfsParent (qNet q hf he) (vertexList q.aBasis.2 q.bBasis.2) n (qVNum q u) (qVNum q j)

/-- The vertex `k` was reached at layer `n` and is adjacent to `j`. -/
def BfsCand (n : ℕ) (u j k : Fin (qVCount q)) : Prop :=
  (bfsPar q hf he n u k).isSome = true ∧ (qNet q hf he).adj (qVNum q k) (qVNum q j)

theorem bfsPar_zero (u j : Fin (qVCount q)) :
    bfsPar q hf he 0 u j = if u = j then some (qVNum q u) else none := by
  classical
  rw [bfsPar, bfsParent]
  by_cases h : u = j
  · simp [h]
  · have hne : qVNum q u ≠ qVNum q j := fun e => h ((qVNum q).injective e)
    simp [h, hne]

theorem bfsPar_keep {n : ℕ} {u j : Fin (qVCount q)} {v : Vertex q.P q.R}
    (h : bfsPar q hf he n u j = some v) : bfsPar q hf he (n + 1) u j = some v := by
  rw [bfsPar] at h ⊢
  simp only [bfsParent, h]

theorem bfsPar_first {n : ℕ} {u j : Fin (qVCount q)} (h : bfsPar q hf he n u j = none)
    (k : Fin (qVCount q)) (hk : BfsCand q hf he n u j k)
    (hmin : ∀ k' : Fin (qVCount q), k' < k → ¬ BfsCand q hf he n u j k') :
    bfsPar q hf he (n + 1) u j = some (qVNum q k) := by
  classical
  have hlen := vertexList_length q.aBasis.2 q.bBasis.2
  have hfind := find?_first
    (fun v => (bfsParent (qNet q hf he) (vertexList q.aBasis.2 q.bBasis.2) n (qVNum q u) v).isSome &&
      decide ((qNet q hf he).adj v (qVNum q j)))
    (vertexList q.aBasis.2 q.bBasis.2) (k.cast hlen.symm) (qVNum q k) (qVNum_get q k) ?_ ?_
  · rw [bfsPar] at h ⊢
    simp only [bfsParent, h]
    exact hfind
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact hk
  · intro k' hk'
    have hlt : (k'.cast hlen).val < k.val := by
      have h1 := Fin.lt_def.mp hk'
      simp only [Fin.val_cast] at h1 ⊢
      exact h1
    have hnot := hmin (k'.cast hlen) (Fin.lt_def.mpr hlt)
    have hget : (vertexList q.aBasis.2 q.bBasis.2).get k' = qVNum q (k'.cast hlen) :=
      qVNum_get' q k'
    simp only [hget]
    simpa [BfsCand, bfsPar] using hnot

theorem bfsPar_none {n : ℕ} {u j : Fin (qVCount q)} (h : bfsPar q hf he n u j = none)
    (hno : ∀ k, ¬ BfsCand q hf he n u j k) : bfsPar q hf he (n + 1) u j = none := by
  classical
  rw [bfsPar] at h ⊢
  simp only [bfsParent, h]
  rw [List.find?_eq_none]
  intro v _
  have hnot := hno ((qVNum q).symm v)
  simpa [BfsCand, bfsPar] using hnot

theorem bfsPar_isSome_iff (n : ℕ) (u v : Fin (qVCount q)) :
    (bfsPar q hf he n u v).isSome = true ↔
      (qNet q hf he).Reach n (qVNum q u) (qVNum q v) := by
  classical
  have hspec := (bfsParent_spec (qNet q hf he) (vertexList q.aBasis.2 q.bBasis.2)
    n (qVNum q u) (qVNum q v)).1
  have hlay := (qNet q hf he).layer_isSome_iff (mem_vertexList q.aBasis.2 q.bBasis.2)
    (n := n) (i := qVNum q u) (j := qVNum q v)
  rw [← hlay, ← hspec]
  rfl

/-- Encoded parent table at BFS layer `n` from source `u`. -/
def bfsParentList (n : ℕ) (u : Fin (qVCount q)) : List ℕ :=
  List.ofFn fun j : Fin (qVCount q) => encOptVertex q (bfsPar q hf he n u j)

theorem bfsParentList_length (n : ℕ) (u : Fin (qVCount q)) :
    (bfsParentList q hf he n u).length = qVCount q := by
  simp [bfsParentList]

theorem bfsParentList_getD (n : ℕ) (u j : Fin (qVCount q)) :
    (bfsParentList q hf he n u).getD j.val 0 = encOptVertex q (bfsPar q hf he n u j) := by
  rw [List.getD_eq_getElem _ _ (by rw [bfsParentList_length]; exact j.isLt)]
  simp [bfsParentList]

end PureParent

section BFSAndWalkRAM

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]

theorem natList_word_ofFn {m : α → ℕ} {f : ∀ i, Fin (m i) → ℕ}
    (hm : Num Γ m) (hf : Num (Γ.bindFin m) (fun z => f z.1 z.2)) :
    Word Γ (fun i => Codec.nat.list.put (List.ofFn (f i))) := by
  apply (hm.put.append (Word.tabulateFin hm (f := fun i j => Codec.nat.put (f i j)) hf.put)).congr
  intro i
  change Codec.nat.put (m i) ++ (List.ofFn fun j => Codec.nat.put (f i j)).flatten =
    Codec.nat.put (List.ofFn (f i)).length ++ (List.ofFn (f i)).flatMap Codec.nat.put
  rw [List.length_ofFn, List.flatMap_def, List.map_ofFn]
  rfl

theorem natList_put_length_le (xs : List ℕ) (B : ℕ) (hB : ∀ x ∈ xs, x ≤ B) :
    (Codec.nat.list.put xs).length ≤ xs.length + 1 + xs.length * (B + 1) := by
  refine Codec.nat.list_length_le xs (B + 1) ?_
  intro x hx
  rw [Codec.nat_length]
  exact Nat.add_le_add_right (hB x hx) 1

theorem anyFin {k : α → ℕ} {P : ∀ i, Fin (k i) → Prop} (hk : Num Γ k)
    (hp : Num (Γ.bindFin k) (fun z => bit (P z.1 z.2))) :
    Num Γ (fun i => bit (∃ j : Fin (k i), P i j)) := by
  refine (bit_not (allFin (P := fun i j => ¬ P i j) hk (bit_not hp))).congr fun i => ?_
  apply congrArg bit
  exact propext not_forall_not

/-- Read one entry of a displayed list of numbers at a bounded index. -/
theorem natList_getD_num {xs : α → List ℕ} {m : α → ℕ}
    (h : Word Γ (fun a => Codec.nat.list.put (xs a))) (hm : ∀ a, (xs a).length = m a)
    (i : ∀ a, Fin (m a)) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => (xs a).getD (i a).val 0) := by
  refine (First.Restrict.get_num h (i := fun a => (i a).cast (hm a).symm)
    (hi.congr fun _ => rfl)).congr fun a => ?_
  rw [List.getD_eq_getElem _ _ (by rw [hm a]; exact (i a).isLt)]
  rfl

/-- Read one entry of a displayed parent table. -/
theorem bfsParEntry (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (u : ∀ i, Fin (qVCount (q i)))
    (prev : Word Γ (fun i => Codec.nat.list.put (bfsParentList (q i) (hf i) (he i) (n i) (u i))))
    (j : ∀ i, Fin (qVCount (q i))) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => encOptVertex (q i) (bfsPar (q i) (hf i) (he i) (n i) (u i) (j i))) :=
  (natList_getD_num prev (fun i => bfsParentList_length (q i) (hf i) (he i) (n i) (u i)) j hj).congr
    fun i => bfsParentList_getD (q i) (hf i) (he i) (n i) (u i) (j i)

private theorem bfsCandBit (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (u : ∀ i, Fin (qVCount (q i)))
    (prev : Word Γ (fun i => Codec.nat.list.put (bfsParentList (q i) (hf i) (he i) (n i) (u i))))
    (j k : ∀ i, Fin (qVCount (q i)))
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit (BfsCand (q i) (hf i) (he i) (n i) (u i) (j i) (k i))) := by
  have hpos : Num Γ (fun i =>
      bit ((bfsPar (q i) (hf i) (he i) (n i) (u i) (k i)).isSome = true)) :=
    (bit_not (First.Quartic.LabelScheme.bit_eq_num (bfsParEntry hf he n u prev k hk)
      (Num.const _ 0))).congr fun i => congrArg bit (propext (encOptVertex_ne_zero (q i) _))
  exact bit_and hpos (adjBit h k j hk hj)

private theorem bfsNext_first (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (u : ∀ i, Fin (qVCount (q i)))
    (prev : Word Γ (fun i => Codec.nat.list.put (bfsParentList (q i) (hf i) (he i) (n i) (u i))))
    (j : ∀ i, Fin (qVCount (q i))) (hj : Num Γ (fun i => (j i).val))
    (hnone : ∀ i, bfsPar (q i) (hf i) (he i) (n i) (u i) (j i) = none)
    (hex : ∀ i, ∃ k, BfsCand (q i) (hf i) (he i) (n i) (u i) (j i) k) :
    Num Γ (fun i => encOptVertex (q i) (bfsPar (q i) (hf i) (he i) (n i + 1) (u i) (j i))) := by
  classical
  have hV : Num Γ (fun i => qVCount (q i)) := vertexCountNum h
  have hCand : Num (Γ.bindFin fun i => qVCount (q i))
      (fun z => bit (BfsCand (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1) (j z.1) z.2)) :=
    bfsCandBit (Γ := Γ.bindFin fun i => qVCount (q i)) (q := fun z => q z.1)
      (h.weaken (Δ := Γ.bindFin fun i => qVCount (q i)) (e := fun z => z.1)
        ⟨some, fun _ _ => rfl⟩)
      (fun z => hf z.1) (fun z => he z.1) (fun z => n z.1) (fun z => u z.1)
      (prev.liftFin _) (fun z => j z.1) (fun z => z.2) (hj.liftFin _) (Num.finIndex Γ _)
  let firstK : ∀ i, Fin (qVCount (q i)) := fun i =>
    (Finset.univ.filter (BfsCand (q i) (hf i) (he i) (n i) (u i) (j i))).min' (by
      obtain ⟨k, hk⟩ := hex i
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
  have hspec : ∀ i, BfsCand (q i) (hf i) (he i) (n i) (u i) (j i) (firstK i) := fun i =>
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hmin : ∀ i (k : Fin (qVCount (q i))), k < firstK i →
      ¬ BfsCand (q i) (hf i) (he i) (n i) (u i) (j i) k := fun i k hk hc =>
    (not_le_of_gt hk) (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
  have hfirst : Num Γ (fun i => (firstK i).val) :=
    firstFin (p := fun i k => BfsCand (q i) (hf i) (he i) (n i) (u i) (j i) k) hV hCand firstK
      hspec (fun i k hk => hmin i k hk)
  refine (hfirst.add (Num.const _ 1)).congr fun i => ?_
  rw [bfsPar_first (q i) (hf i) (he i) (hnone i) (firstK i) (hspec i) (hmin i)]
  simp [encOptVertex]

private theorem bfsNext_new (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (u : ∀ i, Fin (qVCount (q i)))
    (prev : Word Γ (fun i => Codec.nat.list.put (bfsParentList (q i) (hf i) (he i) (n i) (u i))))
    (j : ∀ i, Fin (qVCount (q i))) (hj : Num Γ (fun i => (j i).val))
    (hnone : ∀ i, bfsPar (q i) (hf i) (he i) (n i) (u i) (j i) = none) :
    Num Γ (fun i => encOptVertex (q i) (bfsPar (q i) (hf i) (he i) (n i + 1) (u i) (j i))) := by
  have hV : Num Γ (fun i => qVCount (q i)) := vertexCountNum h
  have hCand : Num (Γ.bindFin fun i => qVCount (q i))
      (fun z => bit (BfsCand (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1) (j z.1) z.2)) :=
    bfsCandBit (Γ := Γ.bindFin fun i => qVCount (q i)) (q := fun z => q z.1)
      (h.weaken (Δ := Γ.bindFin fun i => qVCount (q i)) (e := fun z => z.1)
        ⟨some, fun _ _ => rfl⟩)
      (fun z => hf z.1) (fun z => he z.1) (fun z => n z.1) (fun z => u z.1)
      (prev.liftFin _) (fun z => j z.1) (fun z => z.2) (hj.liftFin _) (Num.finIndex Γ _)
  have hAny := anyFin (P := fun i k => BfsCand (q i) (hf i) (he i) (n i) (u i) (j i) k) hV hCand
  apply cases_word hAny
  · exact bfsNext_first (Γ := Γ.reindex Subtype.val) (q := fun i => q i.val)
      (h.weaken (Δ := Γ.reindex Subtype.val) (e := Subtype.val) ⟨id, fun _ _ => rfl⟩)
      (fun i => hf i.val) (fun i => he i.val) (fun i => n i.val) (fun i => u i.val)
      (prev.reindex _) (fun i => j i.val) (hj.reindex _) (fun i => hnone i.val)
      (fun i => i.property)
  · have hzero : Num (Γ.reindex (@Subtype.val α fun i =>
          ¬ ∃ k, BfsCand (q i) (hf i) (he i) (n i) (u i) (j i) k))
        (fun i => encOptVertex (q i.val)
          (bfsPar (q i.val) (hf i.val) (he i.val) (n i.val + 1) (u i.val) (j i.val))) := by
      refine (Num.const _ 0).congr fun i => ?_
      rw [bfsPar_none (q i.val) (hf i.val) (he i.val) (hnone i.val)
        (fun k hk => i.property ⟨k, hk⟩)]
      rfl
    exact hzero

private theorem bfsParentStep (h : Known Γ q) (hf : ∀ i, (q i).full)
    (he : ∀ i, (q i).individual) (n : α → ℕ) (u : ∀ i, Fin (qVCount (q i)))
    (prev : Word Γ (fun i =>
      Codec.nat.list.put (bfsParentList (q i) (hf i) (he i) (n i) (u i)))) :
    Word Γ (fun i => Codec.nat.list.put (bfsParentList (q i) (hf i) (he i) (n i + 1) (u i))) := by
  have hV : Num Γ (fun i => qVCount (q i)) := vertexCountNum h
  refine natList_word_ofFn (m := fun i => qVCount (q i))
    (f := fun i j => encOptVertex (q i) (bfsPar (q i) (hf i) (he i) (n i + 1) (u i) j)) hV ?_
  have h₁ := h.weaken (Δ := Γ.bindFin fun i => qVCount (q i)) (e := fun z => z.1)
    ⟨some, fun _ _ => rfl⟩
  have prev₁ := prev.liftFin (fun i => qVCount (q i))
  have hj := Num.finIndex Γ (fun i => qVCount (q i))
  have cur := bfsParEntry (Γ := Γ.bindFin fun i => qVCount (q i)) (q := fun z => q z.1)
    (fun z => hf z.1) (fun z => he z.1) (fun z => n z.1) (fun z => u z.1)
    prev₁ (fun z => z.2) hj
  have hZero := First.Quartic.LabelScheme.bit_eq_num cur (Num.const _ 0)
  apply cases_word hZero
  · exact bfsNext_new
      (Γ := (Γ.bindFin fun i => qVCount (q i)).reindex Subtype.val) (q := fun z => q z.val.1)
      (h₁.weaken (Δ := (Γ.bindFin fun i => qVCount (q i)).reindex Subtype.val)
        (e := Subtype.val) ⟨id, fun _ _ => rfl⟩)
      (fun z => hf z.val.1) (fun z => he z.val.1) (fun z => n z.val.1) (fun z => u z.val.1)
      (prev₁.reindex _) (fun z => z.val.2) (hj.reindex _)
      (fun z => (encOptVertex_eq_zero _ _).mp z.property)
  · have hkeep : Num ((Γ.bindFin fun i => qVCount (q i)).reindex
          (@Subtype.val (Σ i, Fin (qVCount (q i))) fun z =>
            ¬ encOptVertex (q z.1) (bfsPar (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1) z.2) = 0))
        (fun z => encOptVertex (q z.val.1)
          (bfsPar (q z.val.1) (hf z.val.1) (he z.val.1) (n z.val.1 + 1) (u z.val.1) z.val.2)) := by
      refine (cur.reindex _).congr fun z => ?_
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        ((encOptVertex_ne_zero _ _).mp z.property)
      change encOptVertex _ (bfsPar _ _ _ _ _ _) = encOptVertex _ (bfsPar _ _ _ _ _ _)
      rw [bfsPar_keep _ _ _ hv, hv]
    exact hkeep

/-- Compute the encoded BFS parent table `bfsParentList` at depth `n` in RAM. -/
theorem bfsParentWord (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (u : ∀ i, Fin (qVCount (q i))) (hu : Num Γ (fun i => (u i).val)) :
    Word Γ (fun i => Codec.nat.list.put (bfsParentList (q i) (hf i) (he i) (n i) (u i))) := by
  have hV : Num Γ (fun i => qVCount (q i)) := vertexCountNum h
  have h0 : Word Γ (fun i =>
      Codec.nat.list.put (bfsParentList (q i) (hf i) (he i) 0 (u i))) := by
    refine natList_word_ofFn (m := fun i => qVCount (q i))
      (f := fun i j => encOptVertex (q i) (bfsPar (q i) (hf i) (he i) 0 (u i) j)) hV ?_
    have hu' := hu.liftFin (fun i => qVCount (q i))
    have hj' := Num.finIndex Γ (fun i => qVCount (q i))
    refine (hu'.iteEq hj' (hu'.add (Num.const _ 1)) (Num.const _ 0)).congr fun z => ?_
    rw [bfsPar_zero]
    by_cases heq : u z.1 = z.2
    · simp [heq, encOptVertex]
    · have hv : (u z.1).val ≠ z.2.val := fun e => heq (Fin.ext e)
      simp [heq, hv, encOptVertex]
  let v : α → ℕ → Bits := fun i r =>
    Codec.nat.list.put (bfsParentList (q i) (hf i) (he i) r (u i))
  have accW : Word ((Γ.bindFin n).adjoin (fun z => v z.1 z.2.val))
      (fun z => v z.1 z.2.val) := Word.input ((Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)) none
  have hstep : Word ((Γ.bindFin n).adjoin (fun z => v z.1 z.2.val))
      (fun z => v z.1 (z.2.val + 1)) :=
    bfsParentStep (Γ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)) (q := fun z => q z.1)
      (h.weaken (Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)) (e := fun z => z.1)
        ⟨fun k => some (some k), fun _ _ => rfl⟩)
      (fun z => hf z.1) (fun z => he z.1) (fun z => z.2.val) (fun z => u z.1) accW
  have hB : Num Γ (fun i => qVCount (q i) + 1 + qVCount (q i) * (qVCount (q i) + 1)) :=
    (hV.add (Num.const _ 1)).add (hV.mul (hV.add (Num.const _ 1)))
  refine Word.iterateFin (v := v) h0 hn hstep hB fun i r _ => ?_
  have hlen : (bfsParentList (q i) (hf i) (he i) r (u i)).length = qVCount (q i) :=
    bfsParentList_length _ _ _ _ _
  have hbound : ∀ x ∈ bfsParentList (q i) (hf i) (he i) r (u i), x ≤ qVCount (q i) := by
    intro x hx
    simp only [bfsParentList, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact encOptVertex_le _ _
  have hle := natList_put_length_le _ (qVCount (q i)) hbound
  rw [hlen] at hle
  exact hle

/-- Observable bit for `N.Reach n u v`. -/
theorem reachBit (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (u v : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit ((qNet (q i) (hf i) (he i)).Reach (n i)
      (qVNum (q i) (u i)) (qVNum (q i) (v i)))) := by
  have hpar := bfsParentWord h hf he n hn u hu
  refine (bit_not (First.Quartic.LabelScheme.bit_eq_num (bfsParEntry hf he n u hpar v hv)
    (Num.const _ 0))).congr fun i => ?_
  exact congrArg bit (propext ((encOptVertex_ne_zero (q i) _).trans
    (bfsPar_isSome_iff (q i) (hf i) (he i) (n i) (u i) (v i))))

/-- Observable bit for `N.Last n u v k`. -/
theorem lastBit (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (u v k : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val))
    (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit ((qNet (q i) (hf i) (he i)).Last (n i)
      (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) (k i)))) := by
  have hr := reachBit h hf he n hn u k hu hk
  have heq : Num Γ (fun i => bit (qVNum (q i) (k i) = qVNum (q i) (v i))) :=
    (First.Quartic.LabelScheme.bit_eq_num hk hv).congr fun i =>
      congrArg bit (propext (Fin.val_inj.trans (qVNum (q i)).injective.eq_iff.symm))
  have hadj := adjBit h k v hk hv
  have hor : Num Γ (fun i => bit (qVNum (q i) (k i) = qVNum (q i) (v i) ∨
      (qNet (q i) (hf i) (he i)).adj (qVNum (q i) (k i)) (qVNum (q i) (v i)))) :=
    (bit_not (bit_and (bit_not heq) (bit_not hadj))).congr fun i =>
      congrArg bit (propext (by tauto))
  exact bit_and hr hor

end BFSAndWalkRAM

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
