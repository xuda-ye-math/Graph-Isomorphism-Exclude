module

public import GIE.Records.Blocks
public import GIE.Machine.Unique

@[expose] public section

/-! # Costed disjoint sums of sets and permutations -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

variable {α : Type} {Γ : Context α} {m n : α → ℕ}

theorem left_bit {j : ∀ i, Fin (m i + n i)}
    (hm : Num Γ m) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit ((j i).val < m i)) := by
  apply (hm.iteLe hj (Num.const _ 0) (Num.const _ 1)).congr
  intro i
  split
  · exact (bit_false (Nat.not_lt.mpr ‹_›)).symm
  · exact (bit_true (Nat.lt_of_not_ge ‹_›)).symm

theorem split_num {j : ∀ i, Fin (m i + n i)}
    (hm : Num Γ m) (hj : Num Γ (fun i => (j i).val)) (v : ∀ i, Fin (m i+n i) → ℕ)
    (l : ∀ {β : Type} (e : β → α) (a : ∀ z, Fin (m (e z))),
      Num (Γ.reindex e) (fun z => (a z).val) →
      Num (Γ.reindex e) (fun z => v (e z) ((a z).castAdd (n (e z)))))
    (r : ∀ {β : Type} (e : β → α) (b : ∀ z, Fin (n (e z))),
      Num (Γ.reindex e) (fun z => (b z).val) →
      Num (Γ.reindex e) (fun z => v (e z) (Fin.natAdd (m (e z)) (b z)))) :
    Num Γ (fun i => v i (j i)) := by
  let P i := (j i).val < m i
  unfold Formula.Num
  apply cases_word (left_bit (j := j) hm hj)
  · let e := @Subtype.val α P
    exact l e (fun z => ⟨(j (e z)).val,z.2⟩) (hj.reindex e)
  · let e := @Subtype.val α (fun i => ¬ P i)
    let b : ∀ z, Fin (n (e z)) := fun z => ⟨(j (e z)).val - m (e z),by
      have h : m (e z) ≤ (j (e z)).val := Nat.le_of_not_lt z.2
      have k := (j (e z)).isLt
      omega⟩
    apply (r e b ((hj.sub hm).reindex e)).congr
    intro z
    exact congrArg (v (e z)) (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt z.2)))

theorem blocks_word {a : ∀ i, Name (m i)} {b : ∀ i, Name (n i)}
    (hm : Num Γ m) (hn : Num Γ n) (ha : SetWord Γ a) (hb : SetWord Γ b) :
    SetWord Γ (fun i => blocks (a i) (b i)) := by
  let k i := m i + n i
  apply SetWord.make (hm.add hn)
  apply split_num (j := Sigma.snd) (hm.liftFin k) (Num.finIndex Γ k)
    (fun z j => bit (j ∈ blocks (a z.1) (b z.1)))
  · intro β e i h
    exact (((ha.liftFin k).reindex e).mem i h).congr fun _ =>
      congrArg bit (propext (left_mem _).symm)
  · intro β e i h
    exact (((hb.liftFin k).reindex e).mem i h).congr fun _ =>
      congrArg bit (propext (right_mem _).symm)

theorem combine_word {a : ∀ i, Perm (Fin (m i))} {b : ∀ i, Perm (Fin (n i))}
    (hm : Num Γ m) (hn : Num Γ n) (ha : Scan.Table Γ a) (hb : Scan.Table Γ b) :
    Scan.Table Γ (fun i => combine (a i) (b i)) := by
  let k i := m i + n i
  apply Scan.table (hm.add hn)
  apply split_num (j := Sigma.snd) (hm.liftFin k) (Num.finIndex Γ k)
    (fun z j => (combine (a z.1) (b z.1) j).val)
  · intro β e i h
    have w : Scan.Table _ _ := Word.reindex (ha.liftFin k) e
    exact (w.apply (j := i) h).congr fun _ => by rw [left_apply]; rfl
  · intro β e i h
    have w : Scan.Table _ _ := Word.reindex (hb.liftFin k) e
    exact (((hm.liftFin k).reindex e).add (w.apply (j := i) h)).congr
      fun _ => by rw [right_apply]; rfl

theorem roster_injective (n : ℕ) : Function.Injective (@roster n) := by
  intro a b h
  have eq := Codec.nat.list.injective h
  ext i
  have r := congrArg (fun l : List ℕ => i.val ∈ l) eq
  simpa only [List.mem_map,Fin.val_inj,exists_eq_right,Tables.Subset.Domain.mem_inside]
    using (iff_of_eq r)

end GIE.Records
