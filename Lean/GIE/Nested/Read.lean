module

public import GIE.Nested.Request

@[expose] public section

/-! # Counting, filtering and indexing the two unions -/

noncomputable section
namespace GIE.Nested

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u c : ℕ}

open GI.RAM.First.Quartic.Inflation.Affine.Principal

variable {α : Type} {Γ : Context α} {u c : α → ℕ} {X : ∀ i, Data (c i) (u i)}

abbrev Given (Γ : Context α) {u c : α → ℕ} (X : ∀ i, Data (c i) (u i)) :=
  Wire.Records Γ (fun _ => word rawWord) X

structure Entry (Γ : Context α) {u c : α → ℕ} (a : ∀ i, Weighted (Raw (c i) (u i))) : Prop where
  name : SetWord Γ (fun i => (a i).key.1)
  inside : Written Γ (fun i => (a i).key.2)
  tag : Word Γ (fun i => (a i).tag)
  weight : Word Γ (fun i => Binary.code (a i).weight)

theorem entry {a : ∀ i, Weighted (Raw (c i) (u i))} (w : Word Γ (fun i => word rawWord (a i))) :
    Entry Γ a := by
  obtain ⟨z,k⟩ := readPair w
  exact ⟨(readPair z).1,(readPair z).2,(readPair k).1,(readPair k).2⟩

theorem entries (h : Given Γ X) :
    Entry (Γ.bindFin fun i => (X i).length) (fun z => (X z.1).get z.2) := entry h.entries

theorem union_word (h : Given Γ X) : Listed Γ (fun i => union (X i)) := by
  have t := h.filter (fun _ a => a.weight ≠ 0)
    (bit_not (equal_bits (entries h).weight (Word.const _ (Binary.code 0))))
  have w := t.flatMap (B := fun i => Name (u i)) (g := fun _ => roster)
    (fun _ a => a.key.2) (entries t).inside
  exact w.dedup (fun _ => roster_injective _)

theorem equal_name {a b : ∀ i, Name (u i)} (x : SetWord Γ a) (y : SetWord Γ b) :
    Num Γ (fun i => bit (a i = b i)) :=
  (equal_num x y).congr fun i => congrArg bit (propext (roster_injective (u i)).eq_iff)

theorem contains {l : ∀ i, List (Name (u i))} {a : ∀ i, Name (u i)}
    (h : Written Γ l) (b : SetWord Γ a) :
    Num Γ (fun i => bit (a i ∈ (l i).toFinset)) := by
  have t := equal_name (read_entries h) (b.liftFin _)
  apply (bit_exists (q := fun i j => (l i).get j = a i) h.count t).congr
  intro i
  rw [List.mem_toFinset,List.mem_iff_get]

theorem identify {A : ∀ i, Support (u i)} {j : ∀ i, Fin (A i).names.length}
    (h : Listed Γ A) (b : SetWord Γ (fun i => (A i).names.get (j i))) :
    Num Γ (fun i => (j i).val) := by
  let n i := (A i).names.length
  refine firstFin (p := fun i k => (A i).names.get k = (A i).names.get (j i)) h.count
    (equal_name (read_entries h) (b.liftFin n)) j (fun _ => rfl) ?_
  intro i k lt e
  have he := (A i).nodup.get_inj_iff.mp e
  exact (ne_of_lt lt) (congrArg Fin.val he)

end GIE.Nested
