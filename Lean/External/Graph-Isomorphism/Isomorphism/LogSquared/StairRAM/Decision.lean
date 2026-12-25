module

public import Isomorphism.LogSquared.StairRAM.Endpoint

@[expose] public section

/-!
# Numerical decision and outgoing word at the stopping slice
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Scan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine

variable {α : Type} {Γ : Context α} {x : α → Sample}
    (h : Given Γ x .logSquared)

include h

theorem test (c : Rules) (hr : ∀ i, Origin.Residual (whole (x i).j) c (x i).hd) :
    Num Γ (fun i => bit (Stair.Fits (whole (x i).j) (x i).hd c)) := by
  have v := Cap.fixed_power ((h.degree.add (Num.const Γ 2)).add (Cap.log_num h.measure)) c.index
  apply (v.iteLt (upper h) (Num.const Γ 0) (Num.const Γ 1)).congr
  intro i
  rw [whole_fits _ _ _ (hr i)]
  split
  · rename_i ht
    exact (bit_false ht.not_ge).symm
  · rename_i ht
    exact (bit_true (le_of_not_gt ht)).symm

theorem question :
    Word Γ (fun i => ShortRead.Second.question (x i).j.measure
      (Stair.question (whole (x i).j) (x i).hd).pureTop) := by
  have t := ShortRead.parseExact (p := fun i => (x i).t.packet) h.single
  have w := QuarticProjection.Inflation.segment_word (t := fun i => (x i).t)
    (fun i => (path (x i)).last) (fun i => (path (x i)).ascending) t (endpoint h)
  exact h.measure.put.append (Slices.pureTop
    (t := fun i => Stair.question (whole (x i).j) (x i).hd) w)

end GI.LogSquared.Wide.Wire.Scan
end
