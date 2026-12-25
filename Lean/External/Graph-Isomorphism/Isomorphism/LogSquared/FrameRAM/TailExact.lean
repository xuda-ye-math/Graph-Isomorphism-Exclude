module

public import Isomorphism.LogSquared.FrameRAM.TailFrame

@[expose] public section

/-! # Translate the passive affine reply back into the original right coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.Faithful.Ordinary.Matching GI.Auxiliary.SingleExponential.Central.Encoding

namespace Tail
variable {S : Type} [Group S] {n m : ℕ} (u : S →* Perm n) (hu : Function.Injective u)
    (ψ : S →* Perm m) (hs : Group.IsSolvable ψ.range)
    (c : GeneratorCoset (S × S))

def aligned : Set (S × S) := {g | ψ g.1 = ψ g.2}

theorem transport (x : S × S) :
    delta ψ x = delta ψ c.rep⁻¹ ↔ x * c.rep ∈ aligned ψ := by
  change _ ↔ ψ (x * c.rep).1 = ψ (x * c.rep).2
  rw [← fixed,delta,delta,sub_left_inj,LinearRight.act_mul]
  exact eq_comm.trans ((matrix ψ).vectors.act_eq_iff
    ((matrix ψ).act x (flag m)) (flag m) c.rep).symm

def finish :=
  Result.shift (sub c) c.rep (job u hu ψ hs c).solve.answer

theorem exact_finish :
    answers (finish u hu ψ hs c) = aligned ψ ∩ c.solutions := by
  refine (Result.shift_exact (sub c) c.rep (job u hu ψ hs c).solve.answer).trans ?_
  refine (congrArg (Set.image (fun x => sub c x * c.rep))
    (job u hu ψ hs c).solve.correct).trans ?_
  apply Eq.trans _ (Result.shifted_hits (listGroup c.generators) c.rep (aligned ψ))
  exact congrArg (Set.image (fun x => sub c x * c.rep))
    (Set.ext fun g => transport ψ c g.val)

def narrow (z : Option (GeneratorCoset (S × S))) :=
  z.bind (finish u hu ψ hs)

theorem exact_narrow (z : Option (GeneratorCoset (S × S))) :
    answers (narrow u hu ψ hs z) = aligned ψ ∩ answers z := by
  cases z with
  | none => exact (Set.inter_empty _).symm
  | some c => exact exact_finish u hu ψ hs c

end Tail

end GI.LogSquared.FrameRAM.ListedPair
end
