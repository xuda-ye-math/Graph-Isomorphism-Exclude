module

public import GIE.Machine.Collect
public import GIE.Columns.Set
public import GIE.Closure.Count

@[expose] public section

/-! # Counted vectors of arbitrary binary words -/

noncomputable section
namespace GIE.Arrays

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

def code {v : ℕ} (a : Fin v → Bits) := records id (List.ofFn a)

def extent (n b : ℕ) := n + 1 + n * (2*b+1)

theorem size {v b : ℕ} {a : Fin v → Bits} (h : ∀ i, (a i).length ≤ b) :
    (code a).length ≤ extent v b := by
  rw [code,records_length,List.length_ofFn,extent]
  apply Nat.add_le_add_left
  have s : ((List.ofFn a).map fun x => 2 * (id x).length + 1).sum ≤
      (List.ofFn a).length * (2*b+1) := by
    have r := ((List.ofFn a).map fun x => 2*(id x).length+1).sum_le_length_nsmul (2*b+1)
      (by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h j)) 1)
    simpa only [List.length_map,smul_eq_mul] using r
  simpa only [List.length_ofFn] using s

theorem extent_num (hn : Num Γ n) (hm : Num Γ m) :
    Num Γ (fun i => extent (n i) (m i)) :=
  (hn.add (.const _ 1)).add (hn.mul (((Num.const _ 2).mul hm).add (.const _ 1)))

def View (Γ : Context α) {n : α → ℕ} (a : ∀ i, Fin (n i) → Bits) :=
  Word Γ (fun i => code (a i))

namespace View

variable {a : ∀ i, Fin (n i) → Bits}

theorem order (h : View Γ a) : Num Γ n :=
  (readNat h).1.congr fun _ => List.length_ofFn

theorem get (h : View Γ a) {j : ∀ i, Fin (n i)} (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => a i (j i)) := by
  have b : Wire.Records Γ (fun _ => id) (fun i => List.ofFn (a i)) := h
  let k i : Fin (List.ofFn (a i)).length := (j i).cast List.length_ofFn.symm
  exact (b.get (i := k) hj).congr fun i => by simp [k]

theorem make (hn : Num Γ n) (h : Word (Γ.bindFin n) (fun z => a z.1 z.2)) :
    View Γ a := by
  have b := Word.tabulateFin hn (f := fun i j => frame (a i j)) (h.length.put.append h)
  exact (hn.put.append b).congr fun i => by
    simp [code,records,List.flatMap_def,List.map_ofFn,Function.comp_def]

theorem lift (h : View Γ a) (m : α → ℕ) :
    View (Γ.bindFin m) (fun z => a z.1) := Word.liftFin h m

theorem adjoin (h : View Γ a) (x : α → Bits) :
    View (Γ.adjoin x) a := Word.pull h id some (fun _ _ => rfl)

end View

end GIE.Arrays
