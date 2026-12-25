module

public import Isomorphism.LogSquared.PayloadRAM.Channels

@[expose] public section

/-! # Separate semantic certificates for one request language at a time -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

namespace Host
variable (y : Host e) {a b : ℕ}

def Writes (R : Stack.Rule) (z : y.extra.Job)
    (act : Wide.Action (y.P.recall (.inr z)) a b) : Prop :=
  let p := atJob z
  ∃ s, Local.Capture y.W y.P y.f (.inr z) act.body (act.visits y.f) s ∧
    R p.word s (p.output (act.body.run y.f))

theorem deliver {C : Code} {k : Jobs.Kind} {z : y.extra.Job}
    {act : Wide.Action (y.P.recall (.inr z)) a b}
    (hk : (atJob z).kind = k) (ok : y.Writes (C k) z act) :
    y.records C z act := by
  subst k
  exact ok

variable {R : Stack.Rule} {z : y.extra.Job} {act : Wide.Action (y.P.recall (.inr z)) a b}

theorem Writes.widen {m n : ℕ} (ok : y.Writes R z act) (ha : a ≤ m) (hb : b ≤ n) :
    y.Writes R z (act.widen (y.P.recall (.inr z)) ha hb) := ok

theorem Writes.charge (ok : y.Writes R z act) (fee : ℕ) :
    y.Writes R z (Stages.charge (y.P.recall (.inr z)) a b fee act) := ok

end Host

end GI.LogSquared.Wide.Wire.Payload
end
