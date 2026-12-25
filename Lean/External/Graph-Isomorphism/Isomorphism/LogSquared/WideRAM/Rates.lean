module

public import Isomorphism.LogSquared.WideRAM.Local

@[expose] public section

/-!
# Uniform bit costs for the two component programs

The top cost may be measured at the enlarged class parameter. The
faithful solver is charged at the actual degree of the synchronized
child. Neither component receives a semantic hint on its input tape.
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

structure Projector (P : Projections c w) (k : ℕ) where
  code : Program
  a : ℕ
  b : ℕ
  run : ∀ d hd N (t : TopQuestion (width d w)) (h : SmallIndex c.index N t),
    Charge code k (header d (ShortRead.Second.project N t))
      (ShortRead.Second.answer t ((P.use d hd).run N t h).1)
      (LogSquaredBudget a b N (width d w))

structure FaithfulPort (f : Responses) (k : ℕ) where
  code : Program
  a : ℕ
  b : ℕ
  run : ∀ d hd (y : Faithful.Input d),
    Charge code k (header d y.payload.encode) (y.encodeReply (f d hd y))
      (LogSquaredBudget a b y.degree d)

namespace Site

variable {P : Projections c w} {f : Responses}
    (p : Projector P k) (q : FaithfulPort f k) (x : Site c w)

theorem project (f : Responses) :
    (x.phase P f).TopRun k p.code
      (LogSquaredBudget (p.a*(w+1+2)^2) p.b (localSize x.z) x.d) := by
  intro s hs clean
  have h := p.run x.d x.hd _ _ (projection_allowed x.z) s hs clean
  exact h.mono (transfer (le_refl _ : width x.d w ≤ (x.d+2)^(w+1)))

theorem child (P : Projections c w) :
    (x.phase P f).ChildRun k q.code
      (LogSquaredBudget q.a q.b ((localSize x.z)^3) x.d) := by
  intro y _ s hs clean
  have h : y.val.degree ≤ (localSize x.z)^3 := by
    rw [y.property]
    exact (Nat.le_add_right _ 2).trans
      (x.z.val.square_le.trans (Nat.pow_le_pow_left (le_max_right _ _) _))
  exact (q.run x.d x.hd y.val s hs clean).mono (LogSquaredBudget.mono h le_rfl)

end Site

end GI.LogSquared.Wide.Wire
end
