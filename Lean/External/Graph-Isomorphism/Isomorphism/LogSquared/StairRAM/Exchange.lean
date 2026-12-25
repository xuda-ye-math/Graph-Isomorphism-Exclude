module

public import Isomorphism.LogSquared.WideRAM.Carry
public import Isomorphism.LogSquared.WideRAM.Check
public import Isomorphism.LogSquared.WideRAM.Simple

@[expose] public section

/-!
# Replaying an affordable stopping slice on the original frame
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}


open GI.Quartic.Large.Linear.Engine (Given)
open GI.Faithful.Layer

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)

def offered (x : Job) (t : Stair.Fits x.F x.hd c) : x.Ask c w :=
  Stair.packet x.F x.hd hc hp t

theorem affordable (hy : Reads Γ y)
    (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u))
    (t : ∀ i, Stair.Fits (y i).F (y i).hd c) (r : ℕ) :
    Replay Γ y P f e (fun i => Stair.query (y i).F (y i).hd hc hp (t i) r) := by
  let z := fun i => (y i).offered hc hp (t i)
  have step := Plays.ask (FrameScan.question hy) (fun i => ((y i).pair P f e (z i)).2)
  apply (step.finish (v := fun i =>
    FrameScan.output (y i) ((y i).responses P f e (z i))) ?_).congr
  · exact fun _ => rfl
  · exact fun _ => rfl
  intro β g hb
  exact FrameScan.back (hy.reindex g)
    (fun i => (y (g i)).responses P f e (z (g i))) hb
    (fun i => ((y (g i)).site (z (g i))).good P f e hf)

end Job

end GI.LogSquared.Wide.Wire
end
