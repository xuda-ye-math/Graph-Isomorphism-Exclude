module

public import GIMachine.First.Affine.Single.Marks.Cycle
public import GIMachine.First.Affine.Chart.Points
public import GIMachine.First.Direct.Mask.Search

@[expose] public section

/-!
# Permutation tables for the marked-letter tests

Each query uses three positions in one copy. Their numbers in the full
domain are computed from the copy index and the size of one copy.
-/

namespace GI.RAM.First.Affine.Single.Marks

open Formula Image GI.Tables.Label.Columns

variable {α : Type} {Γ : Context α} {r v : α → ℕ}
    (x y z : ∀ i, Fin (v i))

theorem distinct_num (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) (hz : Num Γ (fun i => (z i).val)) :
    Num Γ (fun i => bit (distinct (x i) (y i) (z i))) :=
  bit_and (bit_not (Direct.Mask.equal (x := x) (y := y) hx hy))
    (bit_and (bit_not (Direct.Mask.equal (x := x) (y := z) hx hz))
      (bit_not (Direct.Mask.equal (x := y) (y := z) hy hz)))

theorem query_table (k : ∀ i, Fin (r i)) (hr : Num Γ r) (hv : Num Γ v)
    (hk : Num Γ (fun i => (k i).val)) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) (hz : Num Γ (fun i => (z i).val)) :
    Scan.Table Γ (fun i => query (k i) (x i) (y i) (z i)) := by
  have hd := hr.mul hv
  have atX := Chart.tagged hv k hk x hx
  have atY := Chart.tagged hv k hk y hy
  have atZ := Chart.tagged hv k hk z hz
  have a := Direct.Mask.swap (x := fun i => tag (k i) (x i))
    (y := fun i => tag (k i) (y i)) hd atX atY
  have b := Direct.Mask.swap (x := fun i => tag (k i) (x i))
    (y := fun i => tag (k i) (z i)) hd atX atZ
  apply (Word.iteEq (distinct_num x y z hx hy hz) (Num.const _ 1)
    (a.mul b hd) (Scan.Table.identity hd)).congr
  intro i
  simp only [query, bit_eq]
  split <;> rfl

end GI.RAM.First.Affine.Single.Marks
