module

public import Isomorphism.SingleExponential.Chief.Render.Agreement

@[expose] public section

/-!
# All independent lifts for a parsed mixed cell
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM ChiefScan.Layers
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 1100000

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] {r : ∀ i, (z i).Row}

theorem Parsed.lifts (p : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (h : ∀ x : Σ i, (z i).Index (r i) (g i), ((z x.1).atom (r x.1)).Routing
      ((z x.1).termAt (r x.1) (g x.1) x.2))
    (hv : VisibleRouting (Γ.bindFin fun i => ((z i).evalCell (r i) (g i)).D.ambient.length)
      (fun i => z i.1) (fun i => r i.1)
      (fun x => (z x.1).termAt (r x.1) (g x.1) x.2) h) :
    Lifts Γ (fun i => (z i).evalCell (r i) (g i)) :=
  p.liftsOfAgreement s g h hv (fun x => (z x.1).agrees (r x.1) (g x.1) x.2 (h x))

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

end
