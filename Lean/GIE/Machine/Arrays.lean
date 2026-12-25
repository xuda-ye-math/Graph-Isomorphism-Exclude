module

public import GIE.Arrays.Grid
public import GIE.Machine.Vector
public import GIE.Machine.Relocate

@[expose] public section

/-! # Nested paid loops with self-delimiting entries -/

noncomputable section
namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

open GIE.Arrays

universe u
variable {ι : Type u} {x : ι → Bits} {d m n : ι → ℕ} {k j : ℕ}

theorem Routine.view {f : ∀ i, Fin (m i) → Bits} (hm : Count x m)
    (h : Routine j (fun z : Positions m => d z.1) (indexed x m)
      (fun z => f z.1 z.2)) : Routine k d x (fun i => Arrays.code (f i)) := by
  refine Routine.congr ((Routine.fin (f := fun i y => frame (f i y)) hm
    ((h.reserve (k+3)).post (fun _ w => w.length.put.append w))).prepend (w := fun i => Codec.nat.put (m i))
      (fun e a => (hm e a).put)) ?_
  intro i
  simp [Arrays.code,Wire.records,List.flatMap_def,Function.comp_def,
    List.ofFn_eq_map]

abbrev Cells (n m : ι → ℕ) := Positions fun z : Positions n => m z.1

theorem Routine.grid {f : ∀ i, Fin (n i) → Fin (m i) → Bits} (hn : Count x n) (hm : Count x m)
    (h : Routine j (fun z : Cells n m => d z.1.1) (indexed (indexed x n) _)
      (fun z => f z.1.1 z.1.2 z.2)) :
    Routine k d x (fun i => Arrays.grid (f i)) := by
  refine Routine.view (j := 0) (x := x) (d := d) (m := n) (f := fun i j => Arrays.code (f i j)) hn ?_
  refine Routine.view (j := j) (x := indexed x n) (m := fun z : Positions n => m z.1) (d := fun z => d z.1)
    (f := fun z : Positions n => f z.1 z.2) ?_ h
  intro α Γ e a
  exact hm (fun i => (e i).1) (readNat a).2

end GIE.Machine
