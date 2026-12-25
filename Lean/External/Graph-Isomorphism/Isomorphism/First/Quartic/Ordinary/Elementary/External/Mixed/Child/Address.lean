module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Send

@[expose] public section

/-!
# One input code for the nondependent traversal
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

namespace Address

def base (s : Local.Setup) : Prime.Base where
  G := s.G
  ι := s.ι
  P := s.P
  p := s.p
  b := s.b
  v := s.v
  s := s.s
  ℓ := s.ℓ
  positive := s.positive
  policy := s.policy

theorem unique : Function.Injective Prime.Job.a := by
  rintro ⟨B,x⟩ ⟨C,y⟩ h
  have r : B = C := congrArg (fun a : Local.Task => base a.S) h
  subst C
  exact congrArg (Prime.Job.mk B) (eq_of_heq (Local.Task.mk.inj h).2)

def mail : Local.Task → Bits :=
  Function.extend Prime.Job.a Mail.packet (fun _ => [])

theorem code (x : Prime.Job) : mail x.a = Mail.packet x :=
  unique.extend_apply Mail.packet _ _

end Address

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

