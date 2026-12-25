module

public import Isomorphism.SingleExponential.Projection.Chief.Prepare
public import Isomorphism.SingleExponential.Projection.Chief.Word
public import Isomorphism.First.Quartic.Projection.Wide.Return
public import GIMachine.Window.SingleExponential.Price
public import GIMachine.First.Layer.Mark

@[expose] public section

/-!
# Executing the diagonal call inside one reserved register

Register 33 + k retains the full expanded packet until recovery.
The window subprogram preserves this register and the parameters of
the surrounding walk. The last action erases the saved packet.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Chief

open First GI.RAM.Window

open GI.RAM.QuarticProjection.Inflation.Chief (assign)

def writer := Level.compile send

def invoke (k : ℕ) : Program :=
  .seq (copy 0 (33+k) 1) (.seq (writer.code (k+4)) (directProgram (k+8)))

def price (k : ℕ) := 18 + writer.A + directFactor (k+8)

def power := max writer.b 120

theorem call (k e : ℕ) (x : Case) (s : State) (m : ℕ) (hc : Clean k s) (h : Room x e m) :
    RunsTo (invoke k) (s.set 0 x.expanded) ((s.set (33+k) x.expanded).set 0 (x.response e))
      (price k * m^power) := by
  let u := s.set (33+k) x.expanded
  have hu : Clean (k+1) u := Wide.reserved hc _
  have hh : high (k+4) (u.set 0 x.expanded) := fun j hj =>
    (u.set_other (by omega : j ≠ 0) _).trans (hu j (.inr (by omega)))
  have r := (writer.run (k+4) x _ hh (State.set_here ..)).mono
    (Cap.scale h.expanded h.positive (le_max_left writer.b 120))
  have a := (SingleExponentialWindow.direct_run e x.child (k+8) (u.set 0 x.child.payload.encode)
    (State.set_here ..) (fun j hj => (u.set_other (by omega : j ≠ 0) _).trans
      (hu j (by omega)))).mono (Cap.scale h.work h.positive (le_max_right writer.b 120))
  rw [State.set_set] at r a
  refine ((Wide.save s x.expanded hc).seq (r.seq a)).mono ?_
  rw [price, Nat.add_mul, Nat.add_mul]
  have hp : m ≤ m ^ power := Nat.le_self_pow (by unfold power; omega) _
  have hl := h.expanded
  unfold power at *
  omega

theorem release (k e : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ (x : Case) (s : State) (m : ℕ),
      Clean k s → Room x e m →
      RunsTo p ((s.set (33+k) x.expanded).set 0 (x.response e)) (s.set 0 (x.output e))
        (A*m^b) := by
  obtain ⟨p,A,b,r⟩ := assign (α := Case) (u := fun x : Case => x.response e) (v := Case.expanded)
    (w := fun x => x.output e) (receive e) (k+1) (33+k) (by omega) (by omega)
  refine ⟨.seq p (clear (33+k)),A+2,max b 1,?_⟩
  intro x s m hc h
  have u := (r x (s.set (33+k) x.expanded) m (State.set_here ..) (Wide.reserved hc _)
    h.reply h.expanded).mono (Cap.scale le_rfl h.positive (le_max_left b 1))
  refine (u.seq (Wide.erase k s x.expanded (x.output e) hc)).mono ?_
  rw [Nat.add_mul]
  have hl := h.expanded
  have hp : m ≤ m ^ max b 1 := Nat.le_self_pow (by omega) _
  omega

end GI.RAM.QuarticProjection.SingleExponential.Chief
