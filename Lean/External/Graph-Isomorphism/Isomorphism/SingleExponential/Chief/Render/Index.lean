module

public import Isomorphism.SingleExponential.Chief.Render.Access
public import Isomorphism.SingleExponential.Chief.Render.Motion
public import Isomorphism.SingleExponential.Chief.Render.Schreier

@[expose] public section

/-!
# A mixed row with its actual subgroup generators
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
include h s

theorem generatorMotion (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Spectral.At Γ (fun i => ((z i).evalCell (r i) (g i)).D.gens) u) :
    Motion Γ (fun i => (z i).evalCell (r i) (g i))
      (fun i => ((z i).evalCell (r i) (g i)).D.map (u i)) :=
  h.memberMotion s g u (hu.readPerm (fun i => (z i).subAct (r i))
    h.shown.data.degree (h.actualGens s g))

set_option maxHeartbeats 1200000 in
theorem indexed : Indexed Γ (fun i => (z i).evalCell (r i) (g i)) where
  toAccess := h.access s g
  letter inc := (h.weaken inc).isLetter
  generators _ := rfl
  number := Atom.Probe.count
    (l := fun i => ((z i).evalCell (r i) (g i)).D.gens)
    (f := fun i => (z i).subAct (r i)) (h.actualGens s g)
  move := by
    intro β Δ e inc u hu
    have q := gensAt s inc
    exact (h.weaken inc).generatorMotion q (fun i => g (e i)) u hu

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
