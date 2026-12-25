module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixTest

@[expose] public section

/-! # Evaluate a pair of numerical ranks in the actual recognition order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Wide.Wire.CoordinatePlay.PointBoard
variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

def atPair (p : Format) (k : ℕ) (a : Presentation) (f : RepresentationOf p k a) :=
  ranked a.rows f.matrix (tuples p.table.rows k)

theorem CoordinateTable.fixedAt (w : CoordinateTable Γ u m d r) {b c : α → ℕ}
    (hb : Num Γ b) (hc : Num Γ c) (t : Bool) :
    Num Γ (fun i => bit (atPair (u i) (m i) (d i) (r i) (b i) (c i) t)) := by
  let n := fun i => (d i).n
  let l := fun z : Σ i, Fin (n i) => rowCount u m z.1
  have a := w.entries.lift l
  have v := (w.space.lift n).vector
  have p := Grid.stableTest ((w.space.lift n).lift l) a v t
  have g := bit_eq_num (Num.finIndex Γ n) (hb.liftFin n)
  have k := bit_eq_num (Num.finIndex (Γ.bindFin n) l) ((hc.liftFin n).liftFin l)
  let test := fun (z : Σ i, Fin (n i)) (j : Fin (l z)) =>
    j.val = c z.1 ∧ stable ((r z.1).matrix ((d z.1).rows.get z.2))
      ((vectorsOf u m z.1).get j) t
  have h := bit_exists (q := test) (w.space.rows.count.liftFin n) (bit_and k p)
  exact bit_exists (q := fun i j => j.val = b i ∧ ∃ k, test ⟨i,j⟩ k)
    w.rows.count (bit_and g h)

end GI.LogSquared.Wide.Wire.ModelPlay
end
