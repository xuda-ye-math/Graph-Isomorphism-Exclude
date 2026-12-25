module

public import Isomorphism.LogSquared.WideRAM.Visible
public import GIReduce.Bound.LogSquared.Wide.Resume
public import Isomorphism.First.Quartic.Ordinary.Layers.Options

@[expose] public section

/-!
# Exact branches of the charged continuation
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

variable {n p : ℕ} {j : Internal n} {F : Frame j} {hd : 5 ≤ n}
    (U : Origin.Continuation c w hd) (hc : c.prices.bits = Origin.bits w p)
    (r : ℕ) (he : F.Exact)

theorem chosen (a : Origin.Action F c w p)
    (h : Origin.choose F c w p hd = some a) :
    (U.compile hc r).expand j F he = .charge (j.measure^r) (a.query hc r) := by
  dsimp only [Origin.Continuation.compile]
  split
  · rename_i b hb
    rw [Option.some.inj (hb.symm.trans h)]
  · rename_i hn
    exact (Option.some_ne_none _ (h.symm.trans hn)).elim

theorem skipped (h : Origin.Residual F c hd) :
    (U.compile hc r).expand j F he = .charge (j.measure^r) (U.expand j F he h) := by
  dsimp only [Origin.Continuation.compile]
  split
  · rename_i b hb
    exact (Option.some_ne_none _ (hb.symm.trans ((Origin.failure F c w p hd).mpr h))).elim
  · rfl

end GI.LogSquared.Wide.Wire
end
