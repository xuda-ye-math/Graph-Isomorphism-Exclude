module

public import Isomorphism.Rooted.Interface
public import GIMachine.Graph.Rooted.Start

@[expose] public section

/-!
# Bounded evaluations for numbered rooted requests

The bound covers the traversal code. The log of actual service
invocations remains visible to the calling theorem.
-/

namespace GI.Graph.Rooted

open RAM RAM.Rooted RAM.Formula

variable {d deg u v : ℕ} {ctx : Interface} {f : StringSolver d}
    {s t z : State} {p q : Block} {l r : List (Request d)}

def Run (ctx : Interface) (f : StringSolver d) (p : Block)
    (s t : State) (fee : ℕ) (qs : List (Request d)) : Prop :=
  ∃ work, Block.Eval (ctx.port f) p s t work qs ∧ work ≤ fee

namespace Run

theorem basic {a : Program} (h : RunsTo a s t u) : Run ctx f (.basic a) s t u [] := by
  obtain ⟨c,e,b⟩ := h
  exact ⟨c,.basic e,b⟩

theorem mono (h : Run ctx f p s t u l) (e : u ≤ v) : Run ctx f p s t v l := by
  obtain ⟨c,hc,le⟩ := h
  exact ⟨c,hc,le.trans e⟩

theorem seq (a : Run ctx f p s t u l) (b : Run ctx f q t z v r) :
    Run ctx f (.seq p q) s z (1+u+v) (l ++ r) := by
  obtain ⟨_,ha,h1⟩ := a
  obtain ⟨_,hb,h2⟩ := b
  exact ⟨_,.seq ha hb,by omega⟩

theorem stop {test : Test} (e : test.eval s = false) :
    Run ctx f (.loop test p) s s 1 [] := ⟨1,.stop e,le_rfl⟩

theorem step {test : Test} (e : test.eval s = true) (a : Run ctx f p s t u l)
    (b : Run ctx f (.loop test p) t z v r) :
    Run ctx f (.loop test p) s z (1+u+v) (l ++ r) := by
  obtain ⟨_,ha,h1⟩ := a
  obtain ⟨_,hb,h2⟩ := b
  exact ⟨_,.step e ha hb,by omega⟩

theorem invoke {hd : 40 ≤ deg} (free : Free deg s) (ready : s.reg deg = Codec.nat.put d)
    (a : Request d) :
    Run (channel deg hd) f .call (s.set 0 a.payload.encode)
      (s.set 0 (replyBits a (f a))) 0 [a] := by
  refine ⟨0,.call ⟨⟨free.set (Nat.zero_le _) _,?_⟩,rfl,?_⟩,le_rfl⟩
  · exact (s.set_other (show deg ≠ 0 by omega) _).trans ready
  · exact (s.set_set ..).symm

end Run

/-- A compiled command has one code tree and a polynomial bound independent
of the graphs, degree bound, and solver. -/
structure Command (deg : ℕ) (F : State → State) where
  code : Program
  fee : ℕ → ℕ
  poly : Poly fee
  execute : ∀ {s n}, RAM.Rooted.Ready deg n s → RunsTo code s (F s) (fee n)

noncomputable def command {F : State → State} (h : Implements deg F) : Command deg F :=
  let x := h.choose_spec
  ⟨h.choose,x.choose,x.choose_spec.1,fun {_ _} ready => (x.choose_spec.2 _ _ ready).1⟩

structure Engine (deg : ℕ) where
  start : Command deg beginTrial
  equal : Command deg firstCall
  color : Command deg secondCall
  edge : Command deg thirdCall
  next : Command deg RAM.Rooted.advance
  finish : Command deg halt

noncomputable def engine (hd : 40 ≤ deg) : Engine deg :=
  ⟨command (begin_command hd), command (first_command hd), command (second_command hd),
    command (third_command hd), command (advance_command hd), command (halt_command hd)⟩

end GI.Graph.Rooted
