module

public import GIMachine.Graph.Recovery.Listing

@[expose] public section

/-!
# One physical program for both lists and the cross comparison

The transcript indexes the correctness proof. Its sole readable port is
the graph pair. Each existential program is fixed before the transcript.
-/

namespace GI.RAM.Recovery

open Formula GI.Recovery

structure Transcript (p : Program) where
  n : ℕ
  G : SimpleGraph (Fin n)
  H : SimpleGraph (Fin n)
  r : Rows n
  s : Rows n
  t : ℕ
  ans : Option (Equiv.Perm (Fin n))
  left : Square G
  right : Square H
  cross : Correct G H ans
  run : RunsTo p (State.initial (encodeInput r s)) (cleanOutput ((Codec.answer n).put ans)) t
  runLeft : TrialsRun p r left t
  runRight : TrialsRun p s right t

namespace Transcript

variable {p : Program}

def input (x : Transcript p) := encodeInput x.r x.s
def answer (x : Transcript p) : FullReply x.n := (x.ans,listing x.left,listing x.right)
def output (x : Transcript p) := (Codec.fullReply x.n).put x.answer

theorem correct (x : Transcript p) : FullCorrect x.G x.H x.answer :=
  listing_full x.cross x.left x.right

def ports (p : Program) : Context (Transcript p) := ⟨Unit,fun _ => input⟩

theorem assemble (p : Program) : Paid (ports p) Transcript.t output := by
  have hw : Word (ports p) (fun x => encodeInput x.r x.s) := Word.input (ports p) ()
  obtain ⟨hn,hr,hs⟩ := input_words hw
  let v := fun x : Transcript p => (Codec.answer x.n).put x.ans
  have cross : Paid (ports p) Transcript.t v :=
    Paid.invoke hw (fun x => x.run) (Word.input ((ports p).adjoin v) none)
  have left := listing_word (G := Transcript.G) Transcript.left hn hr
    (fun x : Transcript p => x.runLeft)
  have right := listing_word (G := Transcript.H) Transcript.right hn hs
    (fun x : Transcript p => x.runRight)
  exact cross.append (left.append right)

/-- Charge the initial and final word lengths in addition to all executed steps. -/
theorem compile (p : Program) :
    ∃ (q : Program) (A k : ℕ), ∀ x : Transcript p, ∀ size : ℕ,
      x.input.length ≤ size → x.t ≤ size →
      RunsIn q x.input x.output (A*(size+1)^k) := by
  let L : Layout (ports p) := ⟨fun _ => 0,1,2,fun _ => by decide,by decide,fun _ => by decide⟩
  obtain ⟨q,b,hb,exec⟩ := assemble p L
  obtain ⟨A,k,price⟩ := (Poly.input.add hb).add hb
  refine ⟨q,A,k,?_⟩
  intro x size hw ht
  have ready : Ready L (State.initial x.input) x size := by
    refine ⟨fun _ => rfl,fun _ => hw,?_⟩
    intro j hj
    change 2 ≤ j at hj
    simp [State.initial,show j ≠ 0 by omega]
  have h := exec _ _ _ ready ht rfl
  change RunsTo q _ ((State.initial x.input).set 1 (x.output ++ [])) _ at h
  rw [List.append_nil] at h
  have len : x.output.length ≤ b size := by
    simpa [State.initial] using Driver.register_length h 1
  obtain ⟨c,run,le⟩ := h
  exact ⟨c,_,run.halts,State.set_here ..,
    (Nat.add_le_add (Nat.add_le_add hw le) len).trans (price _)⟩

end Transcript
end GI.RAM.Recovery
