module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.Parent

@[expose] public section

/-!
# Displayed chosen walks

Render the vertex sequences of the chosen walks and arrivals.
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

section PureTrace

/-- One backward step of the parent trace on encoded vertex lists. -/
def idxStep (parents : List ℕ) (u : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs =>
    if c = u then c :: cs
    else if parents.getD c 0 = 0 then c :: cs
    else (parents.getD c 0 - 1) :: c :: cs

theorem idxStep_stop {parents : List ℕ} {u : ℕ} {acc : List ℕ}
    (h : acc.headD 0 = u) (hne : acc ≠ []) : idxStep parents u acc = acc := by
  cases acc with
  | nil => exact (hne rfl).elim
  | cons c cs =>
    have hc : c = u := h
    simp only [idxStep, hc, ↓reduceIte]

theorem idxStep_dead {parents : List ℕ} {u : ℕ} {acc : List ℕ}
    (h : ¬ acc.headD 0 = u) (hz : parents.getD (acc.headD 0) 0 = 0) :
    idxStep parents u acc = acc := by
  cases acc with
  | nil => rfl
  | cons c cs =>
    have hc : ¬ c = u := h
    have hz' : parents.getD c 0 = 0 := hz
    simp only [idxStep, hc, hz', ↓reduceIte]

theorem idxStep_push {parents : List ℕ} {u : ℕ} {acc : List ℕ} (hne : acc ≠ [])
    (h : ¬ acc.headD 0 = u) (hz : ¬ parents.getD (acc.headD 0) 0 = 0) :
    idxStep parents u acc = [parents.getD (acc.headD 0) 0 - 1] ++ acc := by
  cases acc with
  | nil => exact (hne rfl).elim
  | cons c cs =>
    have hc : ¬ c = u := h
    have hz' : ¬ parents.getD c 0 = 0 := hz
    simp only [idxStep, hc, hz', ↓reduceIte, List.headD_cons, List.cons_append, List.nil_append]

theorem get_zero_headD (l : List ℕ) (h : 0 < l.length) : l.get ⟨0, h⟩ = l.headD 0 := by
  cases l with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons c cs => rfl

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual)

/-- Encoded vertex-index list of a walk `w`. -/
def walkIdxList {hf : q.full} {he : q.individual}
    {u v : Vertex q.P q.R} (w : (qNet q hf he).Walk u v) : List ℕ :=
  (walkVerts (qNet q hf he) w).map fun x => ((qVNum q).symm x).val

theorem walkIdxList_length {hf : q.full} {he : q.individual}
    {u v : Vertex q.P q.R} (w : (qNet q hf he).Walk u v) :
    (walkIdxList q w).length = w.length + 1 := by
  rw [walkIdxList, List.length_map, walkVerts_length]

open scoped Classical in
/-- Vertices traced back from `v` toward `u` after `r` parent steps at layer `n`. -/
def traceVerts (n : ℕ) (u v : Fin (qVCount q)) (r : ℕ) : List (Vertex q.P q.R) :=
  (traceStep (bfsParent (qNet q hf he) (vertexList q.aBasis.2 q.bBasis.2) n (qVNum q u))
    (qVNum q u))^[r] [qVNum q v]

/-- Encoded trace. -/
def traceIdx (n : ℕ) (u v : Fin (qVCount q)) (r : ℕ) : List ℕ :=
  (traceVerts q hf he n u v r).map fun x => ((qVNum q).symm x).val

theorem traceIdx_zero (n : ℕ) (u v : Fin (qVCount q)) :
    traceIdx q hf he n u v 0 = [v.val] := by
  simp [traceIdx, traceVerts]

theorem traceIdx_ne_nil (n : ℕ) (u v : Fin (qVCount q)) (r : ℕ) :
    traceIdx q hf he n u v r ≠ [] := by
  classical
  intro h
  have hlen := traceStep_nonempty
    (bfsParent (qNet q hf he) (vertexList q.aBasis.2 q.bBasis.2) n (qVNum q u))
    (qVNum q u) (qVNum q v) r
  have h0 : (traceIdx q hf he n u v r).length = 0 := by rw [h]; rfl
  rw [traceIdx, List.length_map] at h0
  rw [traceVerts] at h0
  omega

theorem traceIdx_length_le (n : ℕ) (u v : Fin (qVCount q)) (r : ℕ) :
    (traceIdx q hf he n u v r).length ≤ r + 1 := by
  classical
  rw [traceIdx, List.length_map]
  exact traceStep_length_le _ _ _ r

theorem traceIdx_lt (n : ℕ) (u v : Fin (qVCount q)) (r : ℕ) :
    ∀ x ∈ traceIdx q hf he n u v r, x < qVCount q := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact ((qVNum q).symm y).isLt

theorem traceIdx_head_lt (n : ℕ) (u v : Fin (qVCount q)) (r : ℕ) :
    (traceIdx q hf he n u v r).headD 0 < qVCount q := by
  have hne := traceIdx_ne_nil q hf he n u v r
  have hlt := traceIdx_lt q hf he n u v r
  cases hl : traceIdx q hf he n u v r with
  | nil => exact (hne hl).elim
  | cons c cs =>
    rw [hl] at hlt
    exact hlt c (List.mem_cons_self ..)

theorem traceIdx_succ (n : ℕ) (u v : Fin (qVCount q)) (r : ℕ) :
    traceIdx q hf he n u v (r + 1) =
      idxStep (bfsParentList q hf he n u) u.val (traceIdx q hf he n u v r) := by
  classical
  have hsucc : traceVerts q hf he n u v (r + 1) =
      traceStep (bfsParent (qNet q hf he) (vertexList q.aBasis.2 q.bBasis.2) n (qVNum q u))
        (qVNum q u) (traceVerts q hf he n u v r) := by
    rw [traceVerts, Function.iterate_succ_apply']
    rfl
  rw [traceIdx, hsucc, traceIdx]
  cases traceVerts q hf he n u v r with
  | nil => rfl
  | cons c cs =>
    have hget : (bfsParentList q hf he n u).getD ((qVNum q).symm c).val 0 =
        encOptVertex q (bfsParent (qNet q hf he) (vertexList q.aBasis.2 q.bBasis.2) n
          (qVNum q u) c) := by
      rw [bfsParentList_getD, bfsPar, Equiv.apply_symm_apply]
    simp only [List.map_cons, idxStep, traceStep]
    by_cases hc : c = qVNum q u
    · subst hc
      simp only [↓reduceIte, List.map_cons, Equiv.symm_apply_apply]
    · have hidx : ¬ ((qVNum q).symm c).val = u.val := fun e =>
        hc ((qVNum q).symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext e))
      cases hp : bfsParent (qNet q hf he) (vertexList q.aBasis.2 q.bBasis.2) n (qVNum q u) c with
      | none =>
        rw [hp] at hget
        have hz : encOptVertex q none = 0 := rfl
        simp only [hc, hidx, ↓reduceIte, hget, hz, List.map_cons]
      | some p₀ =>
        rw [hp] at hget
        have hnz : ¬ encOptVertex q (some p₀) = 0 := Nat.succ_ne_zero _
        have hval : encOptVertex q (some p₀) - 1 = ((qVNum q).symm p₀).val := rfl
        simp only [hc, hidx, ↓reduceIte, hget, hnz, hval, List.map_cons]

theorem traceIdx_take {n : ℕ} {u v : Fin (qVCount q)}
    (hr : (qNet q hf he).Reach n (qVNum q u) (qVNum q v)) :
    traceIdx q hf he n u v n = walkIdxList q ((qGuide q hf he).take hr) := by
  classical
  have hw : (qNet q hf he).layer (vertexList q.aBasis.2 q.bBasis.2) n (qVNum q u) (qVNum q v) =
      some ((qGuide q hf he).take hr) :=
    (Option.some_get _).symm
  have htr := traceStep_spec (qNet q hf he) (vertexList q.aBasis.2 q.bBasis.2)
    hw n ((qGuide q hf he).bound hr) []
  rw [List.append_nil] at htr
  rw [traceIdx, traceVerts, walkIdxList]
  exact congrArg _ htr

end PureTrace

section BFSAndWalkRAM

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] [∀ i, DecidableEq (G i)]

/-- Display one backward trace step on encoded lists. -/
theorem idxStepWord {parents acc : α → List ℕ} {u m : α → ℕ}
    (hp : Word Γ (fun i => Codec.nat.list.put (parents i)))
    (hacc : Word Γ (fun i => Codec.nat.list.put (acc i))) (hu : Num Γ u)
    (hm : ∀ i, (parents i).length = m i) (hne : ∀ i, acc i ≠ [])
    (hlt : ∀ i, (acc i).headD 0 < m i) :
    Word Γ (fun i => Codec.nat.list.put (idxStep (parents i) (u i) (acc i))) := by
  have head : Num Γ (fun i => (acc i).headD 0) :=
    (First.Restrict.get_num hacc (i := fun i => ⟨0, List.length_pos_of_ne_nil (hne i)⟩)
      (Num.const _ 0)).congr fun i => get_zero_headD _ _
  have hEq := First.Quartic.LabelScheme.bit_eq_num head hu
  apply cases_word hEq
  · refine (hacc.reindex _).congr fun i => ?_
    exact congrArg Codec.nat.list.put (idxStep_stop i.property (hne i.val)).symm
  · have parVal : Num (Γ.reindex (@Subtype.val α fun i => ¬ (acc i).headD 0 = u i))
        (fun i => (parents i.val).getD ((acc i.val).headD 0) 0) :=
      natList_getD_num (Γ := Γ.reindex (@Subtype.val α fun i => ¬ (acc i).headD 0 = u i))
        (xs := fun i => parents i.val) (m := fun i => m i.val) (hp.reindex _) (fun i => hm i.val)
        (fun i => ⟨(acc i.val).headD 0, hlt i.val⟩) (head.reindex _)
    have hZ := First.Quartic.LabelScheme.bit_eq_num parVal (Num.const _ 0)
    apply cases_word hZ
    · refine ((hacc.reindex _).reindex _).congr fun i => ?_
      exact congrArg Codec.nat.list.put (idxStep_dead i.val.property i.property).symm
    · have hSing : Word ((Γ.reindex (@Subtype.val α fun i => ¬ (acc i).headD 0 = u i)).reindex
            (@Subtype.val {i : α // ¬ (acc i).headD 0 = u i} fun i =>
              ¬ (parents i.val).getD ((acc i.val).headD 0) 0 = 0))
          (fun i => Codec.nat.list.put
            [(parents i.val.val).getD ((acc i.val.val).headD 0) 0 - 1]) := by
        refine ((Word.const _ (Codec.nat.put 1)).append
          ((parVal.reindex _).sub (Num.const _ 1)).put).congr fun i => ?_
        change Codec.nat.put 1 ++ Codec.nat.put _ = Codec.nat.put 1 ++ (Codec.nat.put _ ++ [])
        rw [List.append_nil]
        rfl
      refine (First.Atom.Pointwise.concat hSing ((hacc.reindex _).reindex _)).congr fun i => ?_
      exact congrArg Codec.nat.list.put
        (idxStep_push (hne i.val.val) i.val.property i.property).symm

/-- Display the encoded parent trace after `n` steps. -/
theorem traceIdxWord (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (u v : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Word Γ (fun i => Codec.nat.list.put
      (traceIdx (q i) (hf i) (he i) (n i) (u i) (v i) (n i))) := by
  have hV : Num Γ (fun i => qVCount (q i)) := vertexCountNum h
  have hpar := bfsParentWord h hf he n hn u hu
  let st : α → ℕ → Bits := fun i r =>
    Codec.nat.list.put (traceIdx (q i) (hf i) (he i) (n i) (u i) (v i) r)
  have h0 : Word Γ (fun i => st i 0) := by
    refine ((Word.const Γ (Codec.nat.put 1)).append hv.put).congr fun i => ?_
    change _ = Codec.nat.list.put (traceIdx (q i) (hf i) (he i) (n i) (u i) (v i) 0)
    rw [traceIdx_zero]
    change Codec.nat.put 1 ++ Codec.nat.put (v i).val =
      Codec.nat.put 1 ++ (Codec.nat.put (v i).val ++ [])
    rw [List.append_nil]
  have hstep : Word ((Γ.bindFin n).adjoin (fun z => st z.1 z.2.val))
      (fun z => st z.1 (z.2.val + 1)) := by
    have hparΔ := Word.weaken hpar (Δ := (Γ.bindFin n).adjoin (fun z => st z.1 z.2.val))
      (e := fun z => z.1) ⟨fun k => some (some k), fun _ _ => rfl⟩
    have huΔ := hu.weaken (Δ := (Γ.bindFin n).adjoin (fun z => st z.1 z.2.val))
      (e := fun z => z.1) ⟨fun k => some (some k), fun _ _ => rfl⟩
    have accW : Word ((Γ.bindFin n).adjoin (fun z => st z.1 z.2.val))
        (fun z => Codec.nat.list.put
          (traceIdx (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1) (v z.1) z.2.val)) :=
      Word.input ((Γ.bindFin n).adjoin (fun z => st z.1 z.2.val)) none
    refine (idxStepWord (Γ := (Γ.bindFin n).adjoin (fun z => st z.1 z.2.val))
      (parents := fun z => bfsParentList (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1))
      (acc := fun z => traceIdx (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1) (v z.1) z.2.val)
      (u := fun z => (u z.1).val)
      (m := fun z => qVCount (q z.1)) hparΔ accW huΔ
      (fun z => bfsParentList_length (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1))
      (fun z => traceIdx_ne_nil (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1) (v z.1) z.2.val)
      (fun z => traceIdx_head_lt (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1) (v z.1)
        z.2.val)).congr fun z => ?_
    exact congrArg Codec.nat.list.put
      (traceIdx_succ (q z.1) (hf z.1) (he z.1) (n z.1) (u z.1) (v z.1) z.2.val).symm
  have hB : Num Γ (fun i => (n i + 1) + 1 + (n i + 1) * (qVCount (q i) + 1)) :=
    ((hn.add (Num.const _ 1)).add (Num.const _ 1)).add
      ((hn.add (Num.const _ 1)).mul (hV.add (Num.const _ 1)))
  refine Word.iterateFin (v := st) h0 hn hstep hB fun i r hr => ?_
  have hle := natList_put_length_le
    (traceIdx (q i) (hf i) (he i) (n i) (u i) (v i) r) (qVCount (q i))
    (fun x hx => (traceIdx_lt (q i) (hf i) (he i) (n i) (u i) (v i) r x hx).le)
  have hl : (traceIdx (q i) (hf i) (he i) (n i) (u i) (v i) r).length ≤ n i + 1 :=
    (traceIdx_length_le (q i) (hf i) (he i) (n i) (u i) (v i) r).trans
      (Nat.add_le_add_right hr 1)
  have hmul := Nat.mul_le_mul_right (qVCount (q i) + 1) hl
  change (Codec.nat.list.put (traceIdx (q i) (hf i) (he i) (n i) (u i) (v i) r)).length ≤ _
  omega

/-- Reconstruct the encoded vertex list of `(qGuide).take hr` via `traceStep`. -/
theorem takeWalkWord (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (u v : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val))
    (hr : ∀ i, (qNet (q i) (hf i) (he i)).Reach (n i) (qVNum (q i) (u i)) (qVNum (q i) (v i))) :
    Word Γ (fun i => Codec.nat.list.put
      (walkIdxList (q i) ((qGuide (q i) (hf i) (he i)).take (hr i)))) :=
  (traceIdxWord h hf he n hn u v hu hv).congr fun i =>
    congrArg Codec.nat.list.put (traceIdx_take (q i) (hf i) (he i) (hr i))

private theorem arrival_walkVerts_old {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [DecidableEq G] [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (hf : q.full) (he : q.individual) {n : ℕ}
    {u v k : Vertex q.P q.R} (hkv : k = v)
    (hlast : (qNet q hf he).Last n u v k) :
    walkVerts (qNet q hf he) ((qGuide q hf he).take hlast.1) =
      walkVerts (qNet q hf he) ((qGuide q hf he).walk ⟨k, hlast⟩) := by
  subst hkv
  rw [(qGuide q hf he).old hlast.1]

/-- Reconstruct the encoded vertex list of `(qGuide).walk a` for an arrival `a`. -/
theorem arrivalWalkWord (h : Known Γ q) (hf : ∀ i, (q i).full) (he : ∀ i, (q i).individual)
    (n : α → ℕ) (hn : Num Γ n)
    (u v k : ∀ i, Fin (qVCount (q i)))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val))
    (hk : Num Γ (fun i => (k i).val))
    (hlast : ∀ i, (qNet (q i) (hf i) (he i)).Last (n i)
      (qVNum (q i) (u i)) (qVNum (q i) (v i)) (qVNum (q i) (k i))) :
    Word Γ (fun i => Codec.nat.list.put
      (walkIdxList (q i) ((qGuide (q i) (hf i) (he i)).walk
        (⟨qVNum (q i) (k i), hlast i⟩ : (qNet (q i) (hf i) (he i)).Arrival (n i)
          (qVNum (q i) (u i)) (qVNum (q i) (v i)))))) := by
  have hpref := takeWalkWord h hf he n hn u k hu hk (fun i => (hlast i).1)
  have heq : Num Γ (fun i => bit (qVNum (q i) (k i) = qVNum (q i) (v i))) :=
    (First.Quartic.LabelScheme.bit_eq_num hk hv).congr fun i =>
      congrArg bit (propext (Fin.val_inj.trans (qVNum (q i)).injective.eq_iff.symm))
  apply cases_word heq
  · let e := @Subtype.val α (fun i => qVNum (q i) (k i) = qVNum (q i) (v i))
    refine (hpref.reindex e).congr fun i => congrArg Codec.nat.list.put ?_
    dsimp only [walkIdxList]
    exact congrArg (List.map fun x => ((qVNum (q (e i))).symm x).val)
      (arrival_walkVerts_old (q (e i)) (hf (e i)) (he (e i)) i.property (hlast (e i)))
  · let e := @Subtype.val α (fun i => qVNum (q i) (k i) ≠ qVNum (q i) (v i))
    have hsing : Word (Γ.reindex e) (fun i => Codec.nat.list.put [(v (e i)).val]) := by
      refine ((Word.const _ (Codec.nat.put 1)).append (hv.reindex e).put).congr fun i => ?_
      change Codec.nat.put 1 ++ Codec.nat.put (v (e i)).val =
        Codec.nat.put 1 ++ (Codec.nat.put (v (e i)).val ++ [])
      rw [List.append_nil]
    refine (First.Atom.Pointwise.concat (hpref.reindex e) hsing).congr fun i =>
      congrArg Codec.nat.list.put ?_
    dsimp only [walkIdxList]
    have hadj : (qNet (q (e i)) (hf (e i)) (he (e i))).adj
        (qVNum (q (e i)) (k (e i))) (qVNum (q (e i)) (v (e i))) :=
      (hlast (e i)).2.resolve_left i.property
    have hweq : (qGuide (q (e i)) (hf (e i)) (he (e i))).walk
        (⟨qVNum (q (e i)) (k (e i)), hlast (e i)⟩ : _) =
        ((qGuide (q (e i)) (hf (e i)) (he (e i))).take (hlast (e i)).1).push hadj :=
      (qGuide (q (e i)) (hf (e i)) (he (e i))).edge (hlast (e i)).1 hadj
    rw [hweq, walkVerts, List.map_append, List.map_singleton, Equiv.symm_apply_apply]

end BFSAndWalkRAM

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths
