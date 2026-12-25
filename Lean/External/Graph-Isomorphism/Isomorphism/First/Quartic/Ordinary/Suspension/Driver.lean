module

public import Isomorphism.First.Quartic.Ordinary.Residual.Trace
public import GIMachine.Quartic.Ordinary.Suspension.Data

@[expose] public section

/-!
# A finite dispatch loop for tagged calls

The compiler supplies an entry point and a resumption point. The
controller acts on a single completed interval. A suspended word is
stored by the child call, and its caller is re-entered only on return.
-/

namespace GI.Quartic.OrdinaryRAM.Suspension

open GI.RAM GI.RAM.QuarticSuspension GI.RAM.FrameTable.Promotion
open GI.Graph.FirstPlans.Alternative.Candidate.Source

variable {k d : ℕ} {B : Block} {s : State}

def compiled (k : ℕ) (B : Block) := compile (34+k) (35+k) B

def select (k : ℕ) (B : Block) : Program :=
  .branch (.top (36+k)) (.seq (.op (.pop (36+k))) (compiled k B).resume)
    (compiled k B).enter

def tick (c : Control k) (B : Block) : Program := .seq (select k B) c.react

def driver (c : Control k) (B : Block) : Program :=
  .seq (.loop (.empty (37+k)) (tick c B)) c.cleanup

inductive Segment (c : Control k) (B : Block) : State → State → ℕ → Prop where
  | one {s t n} (running : s.reg (37+k) = []) (body : RunsTo (tick c B) s t n) :
      Segment c B s t (1+n)
  | trans {s t u n m} (h : Segment c B s t n) (g : Segment c B t u m) :
      Segment c B s u (n+m)
  | mono {s t n m} (h : Segment c B s t n) (le : n ≤ m) : Segment c B s t m

theorem Segment.prepend {c : Control k} {t u : State} {n m : ℕ} (h : Segment c B s t n)
    (g : RunsTo (.loop (.empty (37+k)) (tick c B)) t u m) :
    RunsTo (.loop (.empty (37+k)) (tick c B)) s u (n+m) := by
  induction h generalizing m with
  | one running body => exact RunsTo.loop_step (by simp [Test.eval,running]) body g
  | trans _ _ ih jh => rw [Nat.add_assoc]; exact ih (jh g)
  | mono _ le ih => exact (ih g).mono (Nat.add_le_add_right le _)

structure Ready (k d : ℕ) (s : State) : Prop where
  ports : Ports (6+k) s
  degree : s.reg 26 = Codec.nat.put d

theorem Ready.quiet (hs : Ready k d s) : Quiet k s :=
  fun i hi => hs.ports.2 i (by omega)

def context (hs : Ready k d s) (a z : Bits) : Context k d where
  base := base k s a z
  ports := by
    constructor
    · intro i hi
      rw [base,State.set_other _ (show i ≠ 33+k by omega),
        State.set_other _ (show i ≠ 32+k by omega)]
      exact hs.ports.1 _ hi
    intro i hi
    rw [base,State.set_other _ (show i ≠ 33+k by omega),
      State.set_other _ (show i ≠ 32+k by omega)]
    exact hs.quiet i (by omega)
  degree := by
    rw [base,State.set_other _ (show 26 ≠ 33+k by omega),
      State.set_other _ (show 26 ≠ 32+k by omega)]
    exact hs.degree

inductive Head where
  | start (x : Bits)
  | next (e : Call) (w : Bits)

namespace Head

def word : Head → Bits
  | .start x => x
  | .next e _ => e.reply

def saved : Head → Bits
  | .start _ => []
  | .next _ w => w

def code (k : ℕ) (B : Block) : Head → Program
  | .start _ => (compiled k B).enter
  | .next _ _ => (compiled k B).resume

def store (k d : ℕ) : Head → Stores (Context k d)
  | .start x => slot x
  | .next e w => (channel k d).after e w

def live (k : ℕ) (s : State) (a z : Bits) : Head → State
  | .start x => initial k s a z x
  | .next e w => resumed k s a z e.reply w

variable (h : Head) (hs : Ready k d s) (a z : Bits)

include hs in
theorem free : (live k s a z h).reg (37+k) = [] := by
  cases h <;> simp [live,resumed,initial,base,hs.quiet (37+k) (by omega)]

theorem word_read (v : Context k d) : (store k d h v).reg 0 = h.word := by
  cases h <;> simp [store,word,Channel.after,channel,slot,show 0 ≠ 34+k by omega]

theorem saved_read (v : Context k d) : (store k d h v).reg (34+k) = h.saved := by
  cases h with
  | start x => exact slot_free x v _ le_rfl
  | next e w => exact State.set_here ..

theorem code_run {out : Stores (Context k d)} {n : ℕ}
    (run : Batch (code k B h) (store k d h) out n) :
    RunsTo (select k B) (live k s a z h) (out (context hs a z)) (3+n) := by
  have hm : (initial k s a z h.word).reg (36+k) = [] := by
    rw [initial,State.set_other _ (show 36+k ≠ 0 by omega),base,
      State.set_other _ (show 36+k ≠ 33+k by omega),
      State.set_other _ (show 36+k ≠ 32+k by omega)]
    exact hs.quiet _ (by omega)
  cases h with
  | start x =>
    have test : Test.eval (initial k s a z x) (.top (36+k)) = false := by
      simp [Test.eval,show (initial k s a z x).reg (36+k) = [] from hm]
    exact (RunsTo.choose_no (p := .seq (.op (.pop (36+k))) (compiled k B).resume)
      test (run (context hs a z))).mono (by omega)
  | next e w =>
    let input := (initial k s a z e.reply).set (34+k) w
    have he : input.reg (36+k) = [] :=
      (State.set_other _ (show 36+k ≠ 34+k by omega) _).trans hm
    have pop : RunsTo (.op (.pop (36+k))) (input.set (36+k) [true]) input 1 := by
      have p := Executes.op (input.set (36+k) [true]) (.pop (36+k))
      simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set,State.set_eq _ he] at p
      exact p.within
    rw [show 3+n = 1+(1+1+n) by omega]
    exact RunsTo.choose_yes (b := .top (36+k)) (q := (compiled k B).enter)
      (by simp [Test.eval,live,resumed]) (pop.seq (run (context hs a z)))

end Head

end GI.Quartic.OrdinaryRAM.Suspension
