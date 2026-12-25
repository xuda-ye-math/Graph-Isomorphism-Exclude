module

public import Isomorphism.First.Alternative.Kernel.Packet
public import Isomorphism.First.Alternative.Promoted.Entry
public import GIMachine.First.Restrict.Single

@[expose] public section

/-!
# Terminal selector using the prefix stabilizer

Only the list of generators changes. The partition itself, including
the order of its numbered classes, is the canonical terminal forest.
A single word formula for these labels suffices for a fixed program
constructing the full promotion input on every large entry.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.Faithful GI.RAM GI.RAM.FrameTable Candidate.Source

def prefixSelector : TerminalSelector where
  choose hd x hs := Kernel.installed (terminal hd x hs)

structure Sample where
  d : ℕ
  hd : 5 ≤ d
  x : Faithful.Input d
  hs : 1 < x.degree

def Sample.payload (a : Sample) := a.x.payload.encode
def Sample.key (a : Sample) := Promotion.key (terminal a.hd a.x a.hs).cell

def LabelFormula : Prop :=
  Formula.Word (First.Restrict.single Sample.payload) Sample.key

structure LabelCode (k : ℕ) where
  code : Program
  time : ℕ → ℕ
  price : Formula.Poly time
  run : ∀ (a : Sample) (s : State), Promotion.Ports k s →
    RunsTo code (s.set 0 a.payload) ((s.set 20 a.key).set 0 a.payload) (time a.x.degree)

theorem label_code (h : LabelFormula) (k : ℕ) : Nonempty (LabelCode k) := by
  obtain ⟨p,b,hb,run⟩ := Formula.Word.assign h (fun _ => 0) (dst := 20) (base := 26+k)
    (fun _ => by omega) (by omega)
  refine ⟨⟨p,_,hb.comp Kernel.volume_poly,?_⟩⟩
  intro a s hs
  have hr := run (s.set 0 a.payload) a (Kernel.volume a.x.degree) (fun _ => rfl)
    (fun _ => Kernel.payload_size a.x)
    (by rw [State.set_other _ (show 20 ≠ 0 by decide),hs.1 20 (by decide)]; exact Nat.zero_le _)
    (hs.2.set (by decide) _)
  rw [State.swap_set _ (show 0 ≠ 20 by decide)] at hr
  exact hr

namespace LabelCode

variable {k : ℕ} (L : LabelCode (6+k))

def full := Program.seq L.code (Kernel.prepare (6+k))

def cost (n : ℕ) := 1+L.time n+Kernel.prepareCost (6+k) n

theorem polynomial : Formula.Poly L.cost :=
  ((Formula.Poly.const 1).add L.price).add (Kernel.prepare_poly _)

theorem run_full {d : ℕ} (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree) :
    Batch L.full (live (k := k) (d := d) x.degree x.payload.encode)
      (live x.degree (Promotion.input (prefixSelector.choose hd x hs))) (L.cost x.degree) := by
  intro a
  have h := live_ports a x.degree
  have e := (L.run ⟨d,hd,x,hs⟩ _ h).seq (Kernel.prepare_run (terminal hd x hs) _ _ h)
  rw [live_write,live_write] at e
  exact e

def producer : Partitioner k prefixSelector where
  code := L.full
  A := L.polynomial.choose
  b := L.polynomial.choose_spec.choose
  run := by
    intro d hd x hs _
    exact (L.run_full hd x hs).mono ((L.polynomial.choose_spec.choose_spec x.degree).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

end LabelCode

def producer (k : ℕ) (h : LabelFormula) : Partitioner k prefixSelector :=
  (Classical.choice (label_code h (6+k))).producer

end GI.Graph.FirstPlans.Alternative.Promoted
