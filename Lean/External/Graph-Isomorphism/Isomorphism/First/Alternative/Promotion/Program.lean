module

public import Isomorphism.First.Alternative.Promotion.Finish

@[expose] public section

/-!
# Uniform terminal promotion and exact registration

The only decomposition data supplied are the numbered owner vector
with its slot count and the original unextended kernel generators.
No generators of the enlarged group or lift tables are input.
-/

noncomputable section
namespace GI.RAM.FrameTable.Promotion

open GI.Faithful

def program (k : ℕ) := Program.seq start (.seq (promote k) (complete k))
def factor (k : ℕ) := 2 * coefficient k + 2200

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p) (k : ℕ)

theorem run (s : State) (hs : Layout t k s) :
    RunsTo (program k) ((s.set 21 (list (kernel t))).set 0 x.payload.encode)
      ((s.set 0 t.promote.payload.encode).set 1 (installedVector t.frame))
      (factor k * work x.degree) := by
  have ha := start_run t k s hs
  have hb := promote_run t k s hs.free hs.spare hs.h₂₁ hs.h₂₂
  have hc := complete_run t k s hs
  apply (ha.seq (hb.seq hc)).mono
  have hw := allowance_le x.degree
  have hn := work_ge x.degree
  rw [factor,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega

def Ports (k : ℕ) (s : State) := (∀ i, i ≤ 24 → s.reg i = []) ∧ Spare k s

theorem layout {s : State} (hs : Ports k s) : Layout t k (s.set 20 (key t.cell)) := by
  have h : Free s := fun i hi => hs.1 _ (by omega)
  exact ⟨h.set (by decide) _,hs.2.set (by decide) _,rfl,hs.1 21 (by decide),
    hs.1 22 (by decide),hs.1 23 (by decide),hs.1 24 (by decide)⟩

def request (s : State) :=
  ((s.set 20 (key t.cell)).set 21 (list (kernel t))).set 0 x.payload.encode

def result (s : State) :=
  ((s.set 20 (key t.cell)).set 0 t.promote.payload.encode).set 1 (installedVector t.frame)

theorem terminal_run (s : State) (hs : Ports k s) :
    RunsTo (program k) (request t s) (result t s) (factor k * (x.degree+2)^exponent) :=
  run t k _ (layout t k hs)

theorem terminal_exact (s : State) (hs : Ports k s) :
    t.frame.normalized = t.frame ∧
      (∀ a g, t.frame.register.installed.lift a g = t.isolateLift a g) ∧
      RunsTo (program k) (request t s) (result t s) (factor k * (x.degree+2)^exponent) ∧
      ∀ r : t.promote.Reply, t.promote.Good r →
        x.encodeReply (t.recover r) = t.promote.encodeReply r :=
  ⟨(terminal_register t).1,(terminal_register t).2.1,terminal_run t k s hs,recover_word t⟩

end GI.RAM.FrameTable.Promotion
