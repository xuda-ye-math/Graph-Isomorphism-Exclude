module

public import Isomorphism.LogSquared.ReplayRAM.Space

@[expose] public section

/-! # Assemble local execution bounds with a fixed degree-dependent coefficient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Source

variable (A : Source) {k : ℕ}

variable (E : Engine A.actual k)

theorem intervals (a b : ℕ) (h : ∀ v : Visit,
    E.elapsed (A.deck v) ≤ LogSquaredBudget a b v.size v.d) (d : ℕ) (hd : 5 ≤ d) :
    Driver.Local (regs k) E.driver (ready k) (wire d) (fun j a => a = A.answers d hd j)
      (A.driver d hd) (scale d ^ a) b := by
  intro j f hf
  let v : Visit := ⟨d,hd,j⟩
  have eq : f = A.replies v := funext hf
  subst f
  obtain ⟨n,r,p⟩ := E.realize (f := A.replies v) ((A.driver d hd).step j) (A.visits v)
  refine ⟨n,r,(p.trans (h v)).trans ?_⟩
  rw [LogSquaredBudget.scale]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _)

def code := Driver.program (regs k) E.driver

def bill (a b d : ℕ) (j : Faithful.Input d) (hd : 5 ≤ d) :=
  (scale d ^ a + 11) * (j.degree + 2 + 0 + ((A.driver d hd).solve j).tree.cost)^(b+1+8*(0+A.m))

theorem charge (a b : ℕ) (h : ∀ v : Visit,
    E.elapsed (A.deck v) ≤ LogSquaredBudget a b v.size v.d) (d : ℕ) (hd : 5 ≤ d)
    (j : Faithful.Input d) :
    Charge (A.code E) k (header d j.payload.encode) (j.encodeReply (A.answers d hd j))
      (A.bill a b d j hd) := by
  intro s hs hc
  let u := header d j.payload.encode
  have r : ready k (s.set 0 u) := by
    refine ⟨fun i hi => ?_,?_⟩
    · rw [State.set_other _ (show i ≠ 0 by omega)]
      exact hs _ hi
    simpa only [Clean,State.set_other _ (show 2 ≠ 0 by decide),
      State.set_other _ (show 3 ≠ 0 by decide),State.set_other _ (show 4 ≠ 0 by decide)] using hc
  have z := (A.intervals E a b h d hd).run (fun _ => rfl) j
    ((A.prices d hd).tree A.base (by omega) j).1 _ r (mode r) (State.set_here ..)
  change RunsTo _ _ (((s.set 0 u).set 0 _)) _ at z
  rw [State.set_set] at z
  exact z

end Source

end GI.LogSquared.Replay
end
