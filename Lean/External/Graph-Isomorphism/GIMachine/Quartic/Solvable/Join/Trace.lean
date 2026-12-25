module

public import GIMachine.Quartic.Solvable.Join.Answer
public import GIMachine.Quartic.Solvable.Join.Result
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Catalogue

@[expose] public section

/-!
# Trace composition for a quotient and its residual

A successful split uses two calling nodes and one final leaf. If the
quotient is empty the sole continuation is already a leaf. The room
bound for the residual command is required only when that command runs.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control.Join

open Derivation Formula Image GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra.Dispatch (Result)

variable {R : Rule → Prop} {room i k : ℕ}

private theorem size {w : Bits} (hd : (done w).length ≤ room) : w.length ≤ room := by
  rw [done,tag,List.length_append] at hd
  exact (Nat.le_add_left _ _).trans hd

private theorem finish (doneOK : ∀ w, R (prepend 0 (leave w))) {w : Bits}
    (hd : (done w).length ≤ room) : Trace R room 1 (done w) w :=
  .leaf (doneOK w) hd (size hd) rfl le_rfl

private theorem restore_trace
    (ret : ∀ x, accept x → R (prepend 6 x)) (doneOK : ∀ w, R (prepend 0 (leave w)))
    (F : Frame) (b : GeneratorCoset F.N.G) (low : Bits)
    (z : Option (GeneratorCoset (listGroup b.generators)))
    (hj : (join F b.rep low).length ≤ room)
    (hd : (done (shifted F b z)).length ≤ room)
    (tl : Trace R room k low (reply (F.restrict b.generators).act z)) :
    Trace R room (k+3) (join F b.rep low) (shifted F b z) :=
  .branch (l := ⟨low,reply (F.restrict b.generators).act z,done (shifted F b z)⟩)
    (ret _ (accepted F b low z)) hj (size hd) rfl tl (finish doneOK hd) le_rfl

theorem trace (X : Job) (C : X.N.Cut) (j : ℕ) (high : Bits) (a d : ℕ)
    (low : ∀ A : C.lower.Section, ∀ y : GI.FiniteAlgebra.Dispatch.Affine A.frame,
      Result y.solutions 0 a)
    (upper : ∀ A : C.upper.Section, ∀ y : GI.FiniteAlgebra.Dispatch.Affine A.frame,
      Result y.solutions 0 d)
    (ok : ∀ x, acceptDivide x → R (prepend 5 x))
    (ret : ∀ x, accept x → R (prepend 6 x))
    (doneOK : ∀ w, R (prepend 0 (leave w)))
    (hs : (split X C j high).length ≤ room)
    (hd : (done (result X.toFrame (X.x.split C a d low upper).answer)).length ≤ room)
    (hj : ∀ b hb, (upper .all (X.x.onQuotient C)).answer = some b →
      (join X.toFrame b.rep (tag j (X.residual C b hb).packet)).length ≤ room)
    (th : Trace R room i high (reply X.act (upper .all (X.x.onQuotient C)).answer))
    (tl : ∀ b hb, (upper .all (X.x.onQuotient C)).answer = some b →
      Trace R room k (tag j (X.residual C b hb).packet)
        (reply (X.toFrame.restrict b.generators).act
          (low (.inside b.generators) (X.x.residual C b hb)).answer)) :
    Trace R room (i+k+5) (split X C j high)
      (result X.toFrame (X.x.split C a d low upper).answer) := by
  let u := upper .all (X.x.onQuotient C)
  let out := result X.toFrame (X.x.split C a d low upper).answer
  let q : Division := ⟨X,C,j,high,u.answer,u.correct,out⟩
  have hr := ok _ (acceptedDivide X C j high u.answer u.correct out)
  have hn : i+(k+3)+2 ≤ i+k+5 := by omega
  refine Trace.branch (l := ⟨high,reply X.act u.answer,continuation X C j u.answer u.correct⟩)
    hr hs (size hd) rfl th ?_ hn
  change Trace R room (k+3) (continuation q.X q.C q.j q.u q.hu)
    (result X.toFrame (X.x.split C a d low upper).answer)
  cases e : u.answer with
  | none =>
    rw [failure q e,none_answer X C a d low upper e]
    rw [none_answer X C a d low upper e] at hd
    exact Trace.leaf (doneOK [false]) hd (size hd) rfl (by omega)
  | some b =>
    have hb : b.solutions = (X.x.onQuotient C).solutions := by
      have h := u.correct
      rw [e] at h
      exact h
    rw [success q b e hb,some_answer X C a d low upper b hb e]
    rw [some_answer X C a d low upper b hb e] at hd
    exact restore_trace ret doneOK X.toFrame b _ _ (hj b hb e) hd (tl b hb e)

end GI.RAM.First.Quartic.Inflation.Solvable.Control.Join
