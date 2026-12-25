module

public import Isomorphism.LogSquared.PartitionRAM.Traverse

@[expose] public section

/-! # The semantic allowance is the time bound of the actual projector -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Replay
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses Job Site Phase)

open GI.Faithful.Window
variable {c : Rules} {w : ℕ} {P : Projections c w} (pj : Projector P 43)

/-- Preserve the answer chosen by the projector. Record the uniform
machine charge at its own width, before changing parameters. -/
def charged : Projections c w where
  use d h := ⟨fun n t u => ((P.use d h).run n t u |>.1,
    LogSquaredBudget pj.a pj.b n (width d w))⟩
  correct d h n t u := P.correct d h n t u

def actual : Projector (charged pj) 43 where
  code := pj.code
  a := pj.a
  b := pj.b
  run := pj.run

theorem priced (d : ℕ) (hd : 5 ≤ d) : ((charged pj).use d hd).Priced pj.a pj.b :=
  fun _ _ _ => le_rfl

variable (F : Family c w) (e : ℕ)

def prepared (D : Direct (cutoff (params c w e).domains)) : Assembly c w e :=
  Assembly.standard F (charged pj) e D (priced pj)

theorem scripted (D : Direct (cutoff (params c w e).domains)) :
    Scripted (prepared pj F e D) := fun _ _ => rfl

theorem install {R : Lang.Program} {r : ℕ} (win : HJ.Strings R r) (main : GI.CFSG)
    (walk : ∀ f : Responses, (∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) →
      Job.Traversable F (charged pj) f e) :
    (∃ g x y, FullBound g x y ∧ LogSquared.Measured g x y) ∧ Nonempty (Explicit.Wire.Service 39) := by
  obtain ⟨D,p,leaf⟩ := LogSquaredWindow.dispatch win 107 (params c w e).domains
  let S := prepared pj F e D
  exact joint S main (scripted pj F e D) (actual pj) leaf (walk S.f S.good)

end GI.LogSquared.PartitionRAM
end
