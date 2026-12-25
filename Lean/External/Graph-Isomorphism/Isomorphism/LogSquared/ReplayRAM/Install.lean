module

public import Isomorphism.LogSquared.ReplayRAM.Memory

@[expose] public section

/-! # Obtain a recursive program from any priced visible routing -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Routing

variable {A : Source} {k : ℕ} {R : Routing A} (D : R.Local k)

theorem fees (hc : Local.Counted R) (G : Gate R.occurs k) :
    Paid Visit.size Visit.d (fun v => G.fee (R.trace v) (D.time v)) := by
  let c := Paid.const Visit.size Visit.d
  have w := D.space hc
  have raw := (((Paid.input Visit.size Visit.d).add (c 2)).pow 5).mono A.body_size
  have init := raw.change_size G.a G.b
  have turn := (c G.C).mul (w.pow G.e)
  have more := (c G.D).mul ((((c 3).mul w).add (c 3)).pow G.g)
  have rate := (((((c 33).mul w).add (c 24)).add D.paid).add more).add turn
  exact (((((w.add init).add more).add turn).add (hc.mul rate)).add (c 10))

def allowance (a b : ℕ) (x : Deck) := LogSquaredBudget a b (16+x.body.length) x.d

include D in
theorem implement (h : R.Visible) (hc : Local.Counted R) : A.Implemented k := by
  obtain ⟨G⟩ := gate R.occurs k (R.visible h)
  obtain ⟨a,b,cap⟩ := fees D hc G
  have cost (v : Visit) : G.fee (R.trace v) (D.time v) ≤ allowance a b (A.deck v) :=
    (cap v).trans (LogSquaredBudget.mono v.j.degree_le_measure le_rfl)
  refine ⟨⟨G.first D.code,G.next D.code,allowance a b,?_⟩,?_⟩
  · rintro x ⟨v,rfl⟩
    have r := G.beginRun D.code (x := R.trace v) ⟨v,rfl⟩ (D.run v) (cost v)
    simp only [trace,R.exact] at r
    exact r
  have n := (Paid.input Visit.size Visit.d).add (Paid.const _ _ 2)
  exact ((Paid.const _ _ 16).add ((n.pow 5).mono A.body_size)).change_size a b
end Routing

end GI.LogSquared.Replay
end
