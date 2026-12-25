module

public import GIMachine.First.Atom.Pointwise.Points
public import GIMachine.First.Affine.Chart.Locate.Branch.Arithmetic
public import GIMachine.First.Quartic.LabelScheme.Schreier

@[expose] public section

/-!
# Active point sets in increasing order

The roster is the count and the ordered list of points. Both masks and
rosters can be recovered, so splitting uses a prefix of the occupied
points rather than a prefix of the ambient domain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label Formula Image

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem bit_eq_num {m : α → ℕ} (hn : Num Γ n) (hm : Num Γ m) :
    Num Γ (fun a => bit (n a = m a)) := by
  apply (hn.iteEq hm (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem bit_forall {q : ∀ i, Fin (n i) → Prop} (hn : Num Γ n)
    (ht : Num (Γ.bindFin n) (fun z => bit (q z.1 z.2))) :
    Num Γ (fun i => bit (∀ j, q i j)) := by
  apply (bit_isZero (Num.sumFin hn (f := fun i j => bit (¬q i j)) (bit_not ht))).congr
  intro i
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

theorem bit_exists {q : ∀ i, Fin (n i) → Prop} (hn : Num Γ n)
    (ht : Num (Γ.bindFin n) (fun z => bit (q z.1 z.2))) :
    Num Γ (fun i => bit (∃ j, q i j)) := by
  apply (bit_not (bit_isZero (Num.sumFin hn (f := fun i j => bit (q i j)) ht))).congr
  intro i
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

def roster {n : ℕ} (A : Finset (Fin n)) :=
  Codec.nat.list.put (((order n).inside A).map Fin.val)

def SetWord (Γ : Context α) {n : α → ℕ} (A : ∀ i, Finset (Fin (n i))) :=
  Word Γ (fun i => roster (A i))

namespace SetWord

variable {A B : ∀ i, Finset (Fin (n i))}

theorem pull {β : Type} {Δ : Context β} (ha : SetWord Γ A) (e : β → α)
    (r : Γ.Key → Δ.Key) (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    SetWord Δ (fun z => A (e z)) := Word.pull ha e r hr

theorem reindex {β : Type} (ha : SetWord Γ A) (e : β → α) :
    SetWord (Γ.reindex e) (fun z => A (e z)) := Word.reindex ha e

theorem liftFin (ha : SetWord Γ A) (k : α → ℕ) :
    SetWord (Γ.bindFin k) (fun z => A z.1) := Word.liftFin ha k

theorem length (h : SetWord Γ A) :
    Num Γ (fun i => ((order (n i)).inside (A i)).length) := by
  apply (Restrict.count_num (xs := fun i => ((order (n i)).inside (A i)).map Fin.val) h).congr
  exact fun _ => List.length_map _

theorem card (h : SetWord Γ A) : Num Γ (fun i => (A i).card) :=
  h.length.congr (fun _ => Subset.Domain.inside_length _ _)

theorem get (h : SetWord Γ A) (j : ∀ i, Fin ((order (n i)).inside (A i)).length)
    (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (((order (n i)).inside (A i)).get (j i)).val) := by
  let l := fun i => (order (n i)).inside (A i)
  apply (Restrict.get_num (xs := fun i => (l i).map Fin.val) (i := fun i =>
    ⟨(j i).val, by rw [List.length_map]; exact (j i).isLt⟩) h hj).congr
  intro i
  simp only [List.get_eq_getElem,List.getElem_map,l]

theorem mem_entries {l : α → List ℕ}
    (h : Word Γ (fun a => Codec.nat.list.put (l a))) (x : α → ℕ) (hx : Num Γ x) :
    Num Γ (fun a => bit (x a ∈ l a)) := by
  let t := fun i => (l i).length
  have num := Restrict.get_num (xs := fun z : Σ i, Fin (t i) => l z.1)
    (i := Sigma.snd) (h.liftFin t) (Num.finIndex Γ t)
  apply (bit_exists (q := fun i j => (l i).get j = x i)
    (Restrict.count_num h) (bit_eq_num num (hx.liftFin t))).congr
  exact fun i => congrArg bit (propext List.mem_iff_get.symm)

theorem mem (ha : SetWord Γ A) (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => bit (x i ∈ A i)) := by
  apply (mem_entries (l := fun i => ((order (n i)).inside (A i)).map Fin.val) ha _ hx).congr
  intro i
  simp only [List.mem_map,Fin.val_inj,exists_eq_right,Subset.Domain.mem_inside]

theorem make (hn : Num Γ n) (h : Num (Γ.bindFin n) (fun z => bit (z.2 ∈ A z.1))) :
    SetWord Γ A := by
  have count : Num Γ (fun i => (A i).card) := by
    apply (Num.sumFin hn (f := fun i j => bit (j ∈ A i)) h).congr
    intro i
    have eq (x : Fin (n i)) : bit (x ∈ A i) = if x ∈ A i then 1 else 0 := by
      split
      · exact bit_true ‹_›
      · exact bit_false ‹_›
    simp only [eq,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,smul_eq_mul,mul_one]
  have entry : Word (Γ.bindFin n) (fun z =>
      if z.2 ∈ A z.1 then Codec.nat.put z.2.val else []) := by
    apply (Word.iteEq h (Num.const _ 1) (Num.finIndex Γ n).put (Word.const _ [])).congr
    intro z
    simp only [bit_eq]
  have out := Word.tabulateFin hn (f := fun i j =>
    if j ∈ A i then Codec.nat.put j.val else []) entry
  apply (count.put.append out).congr
  intro i
  change _ = Codec.nat.put (((order (n i)).inside (A i)).map Fin.val).length ++
    (((order (n i)).inside (A i)).map Fin.val).flatMap Codec.nat.put
  rw [List.length_map,Subset.Domain.inside_length,List.flatMap_map,
    List.ofFn_eq_map]
  congr 1
  change _ = ((List.finRange (n i)).filter (fun x => decide (x ∈ A i))).flatMap _
  generalize List.finRange (n i) = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.flatten_cons,List.filter_cons,ih]
    by_cases hx : x ∈ A i <;> simp [hx]

theorem full (hn : Num Γ n) :
    SetWord Γ (fun i => (Finset.univ : Finset (Fin (n i)))) :=
  make hn ((Num.const _ 1).congr fun _ => (bit_true (Finset.mem_univ _)).symm)

theorem diff (hn : Num Γ n) (ha : SetWord Γ A) (hb : SetWord Γ B) :
    SetWord Γ (fun i => A i \ B i) := by
  have h := (ha.liftFin n).mem Sigma.snd (Num.finIndex Γ n)
  have k := (hb.liftFin n).mem Sigma.snd (Num.finIndex Γ n)
  apply make hn ((bit_and h (bit_not k)).congr ?_)
  exact fun _ => congrArg bit (propext Finset.mem_sdiff.symm)

theorem half (hn : Num Γ n) (ha : SetWord Γ A) (hc : ∀ i, 2 ≤ (A i).card) :
    SetWord Γ (fun i => (Cut.half (order (n i)) (hc i)).part) := by
  let l := fun i => (order (n i)).inside (A i)
  let t := fun i => (A i).card / 2
  have low := (Atom.Pointwise.split_word (xs := fun i => (l i).map Fin.val) ha
    (Affine.Chart.Locate.Branch.half ha.card)).1
  have hit := mem_entries (l := fun z : Σ i, Fin (n i) =>
    ((l z.1).map Fin.val).take (t z.1)) (low.liftFin n) _ (Num.finIndex Γ n)
  apply make hn (hit.congr ?_)
  intro z
  change bit (z.2.val ∈ ((l z.1).map Fin.val).take (t z.1)) =
    bit (z.2 ∈ ((l z.1).take (t z.1)).toFinset)
  simp only [←List.map_take,List.mem_map,Fin.val_inj,exists_eq_right,List.mem_toFinset]

end SetWord
end GI.RAM.First.Quartic.LabelScheme
