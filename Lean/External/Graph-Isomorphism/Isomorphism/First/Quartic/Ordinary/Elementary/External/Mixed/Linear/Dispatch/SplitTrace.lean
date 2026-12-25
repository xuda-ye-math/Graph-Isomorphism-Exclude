module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Answer
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Rules

@[expose] public section

/-!
# Composing the two endpoint traces

The first failed call returns directly. Otherwise the second call
runs on a coset selected by the lower reply. The final affine step
is part of the local resumption formula and requires no third
recursive call to the subspace machine.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation Formula Image GI.FiniteAlgebra.Transport
open GI.FiniteAlgebra.Dispatch (Result)
open GI.RAM.Quartic.Aligned.Common
open Solvable.Control (runs_of_range leave)

variable {room i k : ℕ}

private theorem size {w : Bits} (hd : (done w).length ≤ room) : w.length ≤ room := by
  rw [done,tag,List.length_append] at hd
  exact (Nat.le_add_left _ _).trans hd

theorem restore_trace (t : Second) (hj : (tag 6 t.input).length ≤ room)
    (hd : (done t.output).length ≤ room)
    (th : Trace valid room k t.high t.response) :
    Trace valid room (k+3) (tag 6 t.input) t.output := by
  have last : Trace valid room 1 (done t.output) t.output :=
    .leaf (leave_ok _) hd (size hd) rfl le_rfl
  exact Trace.branch (l := t.link) (join_ok t.rule ⟨t,rfl⟩) hj (size hd) rfl th last le_rfl

open GI.FiniteAlgebra.Dispatch (Rows effective)
open GI.FiniteAlgebra.Dispatch.Cost (cases_none cases_some along)

variable (X : Job) (C : X.N.Cut) {D : ℕ} (hd : X.N.dimension ≤ D) (a d : ℕ)
    (low : ∀ A : C.lower.Section, ∀ y : Rows A.frame,
      Result y.solutions (Rows.extraCost D) a)
    (upper : ∀ A : C.upper.Section, ∀ y : Rows A.frame,
      Result y.solutions (Rows.extraCost D) d)


theorem trace (j : ℕ) (header : Bits)
    (hs : (split X C j header).length ≤ room)
    (hout : (done (result X.toFrame (splitAnswer X C hd a d low upper))).length ≤ room)
    (hj : ∀ b, (lowerAnswer X C a low).answer = some b →
      (join X C b.rep (header ++ (X.second C b).packet)).length ≤ room)
    (tl : Trace valid room i (tag j (X.lower C).packet)
      (reply X.act (lowerAnswer X C a low).answer))
    (th : ∀ b, (lowerAnswer X C a low).answer = some b →
      Trace valid room k (header ++ (X.second C b).packet)
        (reply (X.toFrame.restrict b.generators).act (upperAnswer X C d upper b).answer)) :
    Trace valid room (i+k+5) (split X C j header)
      (result X.toFrame (splitAnswer X C hd a d low upper)) := by
  let u := lowerAnswer X C a low
  let out := result X.toFrame (splitAnswer X C hd a d low upper)
  let t : Intersection := ⟨X,C,j,header,u.answer,out⟩
  have pay : i+(k+3)+2 ≤ i+k+5 := by omega
  refine Trace.branch (l := t.link) (split_ok t.rule ⟨t,rfl⟩)
    hs (size hout) rfl tl ?_ pay
  change Trace valid room (k+3) (next X C header u.answer)
    (result X.toFrame (splitAnswer X C hd a d low upper))
  cases e : u.answer with
  | none =>
    rw [none_answer X C hd a d low upper e] at hout ⊢
    exact Trace.leaf (leave_ok [false]) hout (size hout) rfl (by omega)
  | some b =>
    have hb : b.solutions = (X.request.interior C).solutions := by
      have h := u.correct
      rw [e] at h
      exact h
    rw [some_answer X C hd a d low upper b hb e] at hout ⊢
    let v : Second := ⟨X,C,b,header ++ (X.second C b).packet,
      (upperAnswer X C d upper b).answer,(combined X C d upper b hb).correct⟩
    exact restore_trace v (hj b e) hout (th b e)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow.Split
