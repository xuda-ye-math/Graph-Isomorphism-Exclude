module

public import Isomorphism.Quartic.Affine.Nonprincipal.Result
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Nonprincipal.Backend
public import Isomorphism.SingleExponential.Affine.Nonprincipal.Finish

@[expose] public section

/-!
# The nonprincipal RAM routine from a perfect-section routine
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Descent GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} {b : Backend i}

theorem Backend.singleExponentialSolve (h : b.singleExponentialRoutine) :
    Routine (fun z : NonprincipalCase i => z.d) (fun z => z.singleExponentialCap)
      (fun z => z.input) b.result := by
  intro α f k
  have hr := route f (Restrict.input (fun a => (f a).input))
  refine Flow.seq (Flow.word hr) (Flow.branch (fun a => tag (f a)) ?_ ?_)
  · let β := {a // tag (f a) = true}
    let w := fun a : β => (pending (f a.val) b a.property).choose
    let g : β → PerfectCase i := fun a => ⟨f a.val,w a⟩
    have hx (a : β) : body (f a.val) = (g a).input :=
      (pending (f a.val) b a.property).choose_spec.1
    have hy (a : β) : b.result (f a.val) = Solvable.reply (g a).u (b.finish (g a)).answer :=
      (pending (f a.val) b a.property).choose_spec.2
    exact (Backend.finish_routine_singleExponential h g k).congr (fun a => (hx a).symm) (fun a => (hy a).symm)
  · let β := {a // tag (f a) = false}
    have hw := Restrict.input (fun a : β => body (f a.val))
    have hm := hw.congr (fun a => answered (f a.val) b a.property)
    exact Flow.word (Fields.split hm).1

theorem Semantic.singleExponentialSolve {s : Semantic i} (h : s.backend.singleExponentialRoutine) :
    Routine (fun z : NonprincipalCase i => z.d) (fun z => z.singleExponentialCap) (fun z => z.input)
      (fun z => Solvable.reply z.u (s.run z.x z.h z.hn z.hs z.noOrigin).answer) := by
  intro α f k
  apply (Backend.singleExponentialSolve h f k).congr (fun _ => rfl)
  intro a
  simp only [Function.comp_apply,Backend.result,s.run_eq]

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
