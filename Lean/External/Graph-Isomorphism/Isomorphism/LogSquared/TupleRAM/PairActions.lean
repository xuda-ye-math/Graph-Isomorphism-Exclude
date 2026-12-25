module

public import Isomorphism.LogSquared.TupleRAM.Pairs

@[expose] public section

/-! # Enumerating the paired alphabet and evaluating its fixed points -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual Matrix
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
variable {u : α → Format} {m : α → ℕ} {z : ∀ i, PairSpace (u i).K (m i)}

theorem pair_choices (s : Space Γ u m) :
    Archive.Visible Γ (fun i => pack (both (u i)))
      (fun i => options (pairList (u i).table (m i)).elements (m i)) := by
  let l := fun i => tuples (u i).table.rows (m i)
  have h (i) : (pairList (u i).table (m i)).elements.length = ((u i).size ^ m i)^2 := by
    change ((l i) ×ˢ (l i)).length = _
    rw [List.length_product,show (l i).length = _ from tuples_size _ _,sq]
    rfl
  apply option_rows (pair_rows s) s.dim
  · apply (s.count.mul s.count).congr
    intro i
    rw [h,← pow_mul,mul_comm 2 _,pow_mul _ (m i) 2,← pow_mul _ (m i) (m i),sq]
  exact fun i => by rw [h]; exact pow_pos (pow_pos (u i).size_pos _) _

open scoped MatrixGroups

theorem pair_test (s : Space Γ u m)
    (x : ∀ i, SL(m i,(u i).K)) (hx : Grid Γ u m (fun i => (x i).val))
    (w : Word Γ (fun i => both (u i) (z i))) :
    Num Γ (fun i => bit ((paired (u i).K (m i)).act (z i) (x i) = z i)) := by
  obtain ⟨a,b⟩ := read_pair (u := u) (m := m) (z := z) w
  have r := (hx.mulVec a s).eq a s
  have t := ((hx.transpose s).mulVec b s).eq b s
  apply (bit_and r t).congr
  intro i
  rw [paired_iff,Matrix.mulVec_transpose]

end GI.LogSquared.Wide.Wire.TuplePlay
end
