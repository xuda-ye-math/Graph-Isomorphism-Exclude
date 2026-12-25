module

public import Isomorphism.LogSquared.ModelRAM.Polar

@[expose] public section

/-! # Test a zero pairing at two ranks in the tuple table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Classical.Twist.Data

def zeroAt {F I : Type} [Field F] [Fintype I] (v : List (I → F)) (b c : ℕ) :=
  ∃ j : Fin v.length, j.val = b ∧
    ∃ k : Fin v.length, k.val = c ∧ dotProduct (v.get j) (v.get k) = 0

abbrev zeroTuple (p : Format) (m : ℕ) := zeroAt (tuples p.table.rows m)

theorem Space.zeroAtRanks {u : α → Format} {m : α → ℕ} (s : Space Γ u m)
    {b c : α → ℕ} (hb : Num Γ b) (hc : Num Γ c) :
    Num Γ (fun i => bit (zeroTuple (u i) (m i) (b i) (c i))) := by
  let n := rowCount u m
  let l := fun z : Σ i, Fin (n i) => n z.1
  have r := (s.lift n).lift l
  have p := ((s.vector.lift l).dot (s.lift n).vector r).eq r.field.null r.field
  have g := bit_eq_num (Num.finIndex Γ n) (hb.liftFin n)
  have k := bit_eq_num (Num.finIndex (Γ.bindFin n) l) ((hc.liftFin n).liftFin l)
  let test := fun (z : Σ i, Fin (n i)) (j : Fin (l z)) =>
    j.val = c z.1 ∧ dotProduct (vectorAt u m z) ((vectorsOf u m z.1).get j) = 0
  have h := bit_exists (q := test) (s.rows.count.liftFin n) (bit_and k p)
  exact bit_exists (q := fun i j => j.val = b i ∧ ∃ k, test ⟨i,j⟩ k) s.rows.count (bit_and g h)

end GI.LogSquared.Wide.Wire.ModelPlay
end
