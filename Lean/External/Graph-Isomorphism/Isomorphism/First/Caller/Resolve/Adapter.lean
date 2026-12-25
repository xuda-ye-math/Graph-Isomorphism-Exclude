module

public import Isomorphism.First.Caller.Resolve.Interface
public import Isomorphism.First.Caller.Resolve.Substitute
public import GIMachine.First.Layout

@[expose] public section

/-!
# One insertion at every wreath call site

The preparation program is relocated above all persistent registers.
It changes only slot zero. The answer from the intersection port is
already the exact encoded wreath reply, so no return code is needed.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Resolve

open GI.RAM GI.Tables GI.Graph.FirstPlans.Alternative

variable {d : ℕ} {r : Rates} (w : Payload) (h : GammaHat d w.baseGroup)
  (hf : w.FaithfulFirst) (q : w.FirstTask h hf r)

theorem recovered (g : Answers d) :
    response w h hf q (w.inducedFirst h hf g r q) =
      (child w h hf q).encodeReply (g (child w h hf q)) :=
  q.val.problem.response_wire (addAuxiliary (w.firstBase h hf) q.val.extra)
    (g (child w h hf q))

theorem induced_valid (g : Answers d) (hg : Valid g) :
    q.val.Good w.p (w.inducedFirst h hf g r q) :=
  q.val.problem.recover_good (addAuxiliary (w.firstBase h hf) q.val.extra)
    _ (hg (child w h hf q))

theorem updated {k : ℕ} {s : State} (hs : (Direct.inner k).prepared d s) (v : Bits) :
    (Direct.inner k).prepared d (s.set 0 v) := by
  refine ⟨⟨hs.1.1,?_⟩,hs.2⟩
  intro i hi
  rw [State.set_other _ (by omega : i ≠ 0)]
  exact hs.1.2 i hi

variable (C : First.Compress.Routine) (k : ℕ)

def prepare := First.relocate 0 (29+k) (C.program (29+k+30))

def adapter := Block.seq (.basic (prepare C k)) .call

def coefficient := C.A (29+k+30)

def price := 1 + coefficient C k * volume w h hf q ^ C.E

theorem prepare_run (s : State) (hs : (Direct.inner k).prepared d s)
    (hr : s.reg 0 = raw w h hf q) :
    RunsTo (prepare C k) s (s.set 0 (child w h hf q).payload.encode)
      (coefficient C k * volume w h hf q ^ C.E) := by
  let R := addAuxiliary (w.firstBase h hf) q.val.extra
  let a := q.val.problem
  have hl := C.run (29+k+30) ((a.group R).gens.map (a.group R).action)
    (a.left.project (a.group R).action) (a.right.project (a.group R).action)
  have ht := First.relocate_run 0 (29+k) _ _ _ _ hl s hr
    (fun i hi => hs.1.2 i (.inr (by omega))) (by omega)
  rw [a.compressed_wire R] at ht
  exact ht

theorem replaces (g : Answers d) :
    Block.Replaces (adapter C k) (rawPort k w h hf (w.inducedFirst h hf g r))
      (port (Direct.inner k) g) (child w h hf) (fun a => price w h hf a C k) := by
  rintro a s _ ⟨hs,hr,rfl⟩
  obtain ⟨n,hn,hb⟩ := prepare_run w h hf a C k s hs hr
  have hi : port (Direct.inner k) g (child w h hf a)
      (s.set 0 (child w h hf a).payload.encode)
      (s.set 0 (response w h hf a (w.inducedFirst h hf g r a))) := by
    refine ⟨updated hs _,State.set_here ..,?_⟩
    rw [recovered]
    exact (State.set_set ..).symm
  exact ⟨_,(Block.Eval.basic hn).seq (.call hi),Nat.add_le_add_left hb 1⟩

end GI.Graph.FirstPlans.Frame.Resolve
