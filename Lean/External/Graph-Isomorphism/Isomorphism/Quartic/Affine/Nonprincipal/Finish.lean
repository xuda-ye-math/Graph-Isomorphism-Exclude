module

public import Isomorphism.Quartic.Affine.Nonprincipal.Backend
public import Isomorphism.Quartic.Affine.Nonprincipal.Read
public import GIMachine.Quartic.Affine.Nonprincipal.View

@[expose] public section

/-!
# Postprocessing the perfect-section reply

Save the unary permutation degree in one private frame during the
subroutine. Restoring the degree suffices to run the original sift
on the exact ordered list returned by that subroutine.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Backend

open Formula Descent GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} {b : Backend i}

theorem finish_routine (h : b.routine) :
    Routine (fun z : PerfectCase i => z.d) (fun z => z.cap)
      PerfectCase.input (fun z => Solvable.reply z.u (b.finish z).answer) := by
  intro α f k
  let w := fun a => Codec.nat.put (f a).m
  have r := (h f (k+1)).framed w
  refine Flow.seq (Flow.word ?_) (r.seq (Flow.word ?_))
  · have hw := Restrict.input (PerfectCase.input ∘ f)
    have hn := (PerfectCase.read f hw).2.1.degree
    exact (Fields.frame_word hn.put).append hw
  let t := fun a => Solvable.reply (f a).u (b.answer (f a))
  have hw := Restrict.input (fun a => Driver.frame (w a) ++ t a)
  obtain ⟨hn,ht⟩ := Fields.split hw
  have hm : Num (Restrict.single (fun a => Driver.frame (w a) ++ t a))
      (fun a => (f a).m) :=
    (Labels.readNat (hn.append ht)).1
  exact Nonprincipal.finish (M := fun a => (f a).M) (fun a => (f a).view) (fun a => (f a).x)
    (fun a => b.answer (f a)) (fun a => b.exact_answer (f a)) hm ht

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Backend
