module

public import Isomorphism.LogSquared.WideRAM.Resolver
public import Isomorphism.LogSquared.ExplicitRAM.Uniform

@[expose] public section

/-!
# A short-call transcript of the complete second round

Use the whole frame with its actual kernel. The response to each
short request is the one used in substitution, and the response
to the parent is exactly the result of that substitution.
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

structure Family (c : Rules) (w : ℕ) where
  use : ∀ d, 5 ≤ d → Solver c d w
  correct : ∀ d h, Correct (use d h)
  a : ℕ
  b : ℕ
  m : ℕ
  u : ℕ
  price : ∀ d h, Priced (use d h) a b m u

structure WholeJob where
  d : ℕ
  hd : 5 ≤ d
  j : Internal d
  compact : j.Compact

namespace WholeJob

variable (A : Family c w) (P : Projections c w) (f : Responses) (e : ℕ) (x : WholeJob)

abbrev Ask (c : Rules) (w : ℕ) := Wide.Packet (whole x.j) c w
def site (z : x.Ask c w) : Site c w := ⟨x.d,x.hd,x.j,z⟩

def script := (A.use x.d x.hd).expand x.j (whole x.j) (whole_exact x.j)
def responses (z : x.Ask c w) := (x.site z).answer P f e
def path := (x.script A).requests (x.responses P f e)
def pair (z : x.Ask c w) := (ShortRead.Second.question x.j.measure z.val,
  z.val.wireReply (x.responses P f e z))
def result := (x.script A).run (x.responses P f e)

def deck : Deck where
  d := x.d
  body := x.j.payload.encode
  log := (x.path A P f e).map (x.pair P f e)
  answer := x.j.encodeReply (x.result A P f e)

theorem same : x.result A P f e =
    (round (A.use x.d x.hd) x.hd e (P.use x.d x.hd) (P.correct _ x.hd) x.j).run
      (fun y : GI.Quartic.Second (params c w e) x.j => f x.d x.hd y.val) := by
  rw [round,Query.run_substitute]
  rfl

end WholeJob

end GI.LogSquared.Wide.Wire
end
