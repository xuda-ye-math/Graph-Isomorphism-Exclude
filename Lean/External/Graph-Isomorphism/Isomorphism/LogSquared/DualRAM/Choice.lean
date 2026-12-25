module

public import Isomorphism.LogSquared.DualRAM.Success

@[expose] public section

/-! # Selecting the least width of minimum price -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

open GI.Vector.Coordinates.Alternating
open Module

open Cut

namespace Given

variable {α : Type} {Γ : Context α} {z : α → SlotInput}
    (h : Given Γ z) (s : ∀ i, Fin ((z i).j + 1))
    (hs : Num Γ (fun i => (s i).val))
include h hs

open GI.RAM.First.Quartic.LabelScheme

theorem best : Num Γ (fun i => bit ((z i).best (s i))) := by
  let n := fun i => (z i).j + 1
  have m : Num Γ n := h.letters.add (Num.const Γ 1)
  have good := (h.lift n).success Sigma.snd (Num.finIndex Γ n)
  have le := Binary.le ((h.price s hs).liftFin n)
    ((h.lift n).price Sigma.snd (Num.finIndex Γ n))
  have wins : Num Γ (fun i => bit (∀ t, (z i).good t →
      SlotInput.price (s i) ≤ SlotInput.price t)) := by
    apply bit_forall m
    apply (bit_not (bit_and good (bit_not le))).congr
    intro i
    exact congrArg bit (propext (by tauto))
  exact bit_and (h.success s hs) wins

omit hs in
theorem choose : Num Γ (fun i => (z i).chosen.val) := by
  let n := fun i => (z i).j + 1
  exact firstFin (p := fun i t => (z i).best t) (h.letters.add (Num.const _ 1))
    ((h.lift n).best Sigma.snd (Num.finIndex Γ n)) (fun i => (z i).chosen)
    (fun i => (z i).optimal) (fun i t => (z i).leftmost t)

end Given

end GI.LogSquared.ShortDual
end
