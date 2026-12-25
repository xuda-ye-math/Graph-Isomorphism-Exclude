module

public import Isomorphism.LogSquared.ModelRAM.Permutations

@[expose] public section

/-! # Generating endomaps inside the matrix count budget -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)
variable {u : α → Format} {m : α → ℕ} {f : ∀ i, Fin (m i) → Fin (m i)}

def label {k : ℕ} (j : Fin k) := Codec.nat.put (j.val+1)

def mapCode {k : ℕ} (f : Fin k → Fin k) := packRow label f

theorem Space.mapCount (s : Space Γ u m) :
    Num Γ (fun i => m i ^ m i) := by
  apply Radix.bounded s.count (Binary.pow (Binary.ofNum s.dim) s.dim)
  intro i
  have h : 2 ≤ (u i).size := by
    rw [Format.size_eq]
    exact (u i).prime.out.two_le.trans (Nat.le_self_pow (NeZero.ne _) _)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _)) _

theorem labels (hm : Num Γ m) :
    Archive.Visible Γ (fun _ => label) (fun i => List.finRange (m i)) := by
  have n := Coeff.fin_length hm
  apply Archive.visible n
  apply ((Num.finIndex Γ (fun i => (List.finRange (m i)).length)).add (Num.const _ 1)).put.congr
  intro z
  simp only [label,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]

theorem Space.endomaps (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    Archive.Visible Γ (fun _ => mapCode) (fun i => functions (m i)) :=
  tuple_rows (labels s.dim) s.dim
    (s.mapCount.congr fun i => by rw [List.length_finRange])
    (fun i => by rw [List.length_finRange]; exact pos i)

theorem map_value (h : Word Γ (fun i => mapCode (f i))) (j : ∀ i, Fin (m i))
    (hj : Num Γ (fun i => (j i).val)) : Num Γ (fun i => (f i (j i)).val) := by
  have w := read_row (f := fun _ => label) (v := f) h j hj
  apply (w.headField.sub (Num.const Γ 1)).congr
  intro i
  have e (n : ℕ) : field (Codec.nat.put n) 0 = n := by
    simpa only [List.append_nil] using field_zero n []
  simp only [label,e,Nat.add_sub_cancel]

end GI.LogSquared.Wide.Wire.ModelPlay
end
