module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.PolarTest

@[expose] public section

/-! # The column search under a verified polar presentation -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual Matrix
open scoped MatrixGroups
variable {u : α → Format} {m : α → ℕ}
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
variable {p : ∀ i, PolarData (u i) (m i)}

open RelativePowerPlay

theorem polar_known
    (v : CoordinateTable Γ u m (fun i => (p i).group) (fun i => (p i).coords)) :
    Known Γ (fun i => (p i).group) (fun i => (p i).letters) := by
  refine ⟨polar_choices v.space p,?_⟩
  intro β Δ f inc j hj x hx
  have r := coordinates v inc
  exact polar_test (p := fun i => p (f i)) r.space
    (fun i => (p (f i)).group.rows.get (j i)) (matrix_entry r j hj) x hx

abbrev polar (z : Tag) {b : Format} {k : ℕ} (p : PolarData b k)
    (e : Decoded (target z).all p.table) :=
  quest z p.group p.letters e.readout

theorem polar_mapped {t : α → Tag} (s : Site Γ t)
    (v : CoordinateTable Γ u m (fun i => (p i).group) (fun i => (p i).coords))
    (e : ∀ i, Decoded (target (t i)).all (p i).table) :
    Mapped Γ (fun i => polar (t i) (p i) (e i)) (fun i => target (t i))
      (fun i => (e i).readout) :=
  mapped s v e (polar_known (p := p) v)

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
