module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Alphabet

@[expose] public section

/-! # The paired search on a decoded special linear cover -/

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

open ModelPlay Star.Residual MatchPlay RelativePowerPlay RelativeCosetPlay
variable {t : α → Tag} {d : α → Presentation} {u : α → Format} {m : α → ℕ}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

def double (b : Format) (k : ℕ) : Alphabet (sl b k) :=
  ⟨PairSpace b.K k,inferInstance,both b,pairList b.table k,k,paired b.K k⟩

theorem paired_known (v : Space Γ u m) (pos : ∀ i, 0 < m i) :
    Known Γ (fun i => sl (u i) (m i)) (fun i => double (u i) (m i)) := by
  refine ⟨pair_choices v,?_⟩
  intro β Δ f inc j hj x hx
  have r := coordinates (v.specialTable pos) inc
  exact pair_test r.space (fun i => (sl (u (f i)) (m (f i))).rows.get (j i))
    (matrix_entry r j hj) (z := x) hx

abbrev linear (z : Tag) (b : Format) (k : ℕ)
    (e : Decoded (target z).all (sl b k).table) :=
  quest z (sl b k) (double b k) e.readout

theorem linear_mapped (s : Site Γ t) (v : Space Γ u m) (pos : ∀ i, 0 < m i)
    (e : ∀ i, Decoded (target (t i)).all (sl (u i) (m i)).table) :
    Mapped Γ (fun i => linear (t i) (u i) (m i) (e i)) (fun i => target (t i))
      (fun i => (e i).readout) :=
  mapped s (v.specialTable pos) e (paired_known v pos)

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
