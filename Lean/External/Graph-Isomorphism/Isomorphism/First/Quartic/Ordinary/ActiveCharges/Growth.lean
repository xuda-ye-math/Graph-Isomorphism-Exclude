module

public import Isomorphism.First.Quartic.Ordinary.Regular.Splice
public import GIMachine.Driver.Growth

@[expose] public section

/-!
# Space occupied by an individual request

A basic instruction increases a fixed register by at most its running
time. A call replaces the register by a reply, which can be longer.
The bound starts afresh at every such replacement. It only uses bounds
on the replies which occur along the given trace.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ActiveCharges

open GI.RAM
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Stores Channel Eval)

variable {X E : Type*} (C : Channel X E) (a : E) (i : ℕ)

def Growth (s t : Stores E) (path : List X) (n : ℕ) : Prop :=
  ∀ M, ((s a).reg i).length ≤ M →
    (∀ x ∈ path, ((C.reply x a).reg i).length ≤ M) →
    ((t a).reg i).length ≤ M+n ∧
      ∀ x ∈ path, ((C.request x a).reg i).length ≤ M+n

variable {C a i} {s t u : Stores E} {l r : List X} {n m : ℕ}

theorem Growth.chain (h : Growth C a i s t l n) (g : Growth C a i t u r m) :
    Growth C a i s u (l ++ r) (1+n+m) := by
  intro M hs hr
  obtain ⟨ht,hl⟩ := h M hs (fun x hx => hr x (List.mem_append_left _ hx))
  obtain ⟨hu,h'⟩ := g (M+n) ht
    (fun x hx => (hr x (List.mem_append_right _ hx)).trans (Nat.le_add_right _ _))
  refine ⟨by omega,fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact (hl x hx).trans (by omega)
  · exact (h' x hx).trans (by omega)

theorem growth {p : Block} (run : Eval C p s t l n) (a : E) (hi : i ≠ C.saved) :
    Growth C a i s t l n := by
  induction run with
  | basic run _ =>
    intro M hs _
    exact ⟨(Driver.register_length (run a) i).trans (Nat.add_le_add_right hs _),
      fun _ h => (List.not_mem_nil h).elim⟩
  | call x w =>
    intro M hs hr
    rw [Channel.before,State.set_other _ hi] at hs
    constructor
    · rw [Channel.after,State.set_other _ hi]
      exact (hr x (List.mem_singleton_self x)).trans (Nat.le_add_right _ _)
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact hs.trans (Nat.le_add_right _ _)
  | seq _ _ left right => exact left.chain right
  | branch _ _ ih =>
    intro M hs hr
    obtain ⟨ht,hl⟩ := ih M hs hr
    exact ⟨ht.trans (by omega),fun x hx => (hl x hx).trans (by omega)⟩
  | stop =>
    intro M hs _
    exact ⟨hs.trans (Nat.le_add_right _ _),fun _ h => (List.not_mem_nil h).elim⟩
  | step _ _ _ _ body tail => exact body.chain tail

theorem traceInput {k d M : ℕ} {input output : X → Bits} {start finish : Bits} {p : Block}
    (run : Eval (schedule k d input output) p (slot start) (slot finish) l n)
    (hstart : start.length ≤ M) (hreplies : ∀ x ∈ l, (output x).length ≤ M)
    (x : X) (hx : x ∈ l) : (input x).length ≤ M+n := by
  have hg := growth run (witness k d) (i := 0) (by change 0 ≠ 34+k; omega)
  simpa only [schedule,slot,State.set_here] using
    (hg M (by simpa only [slot,State.set_here] using hstart)
      (fun y hy => by simpa only [schedule,slot,State.set_here] using hreplies y hy)).2 x hx

end GI.Quartic.OrdinaryRAM.Regular.ActiveCharges
