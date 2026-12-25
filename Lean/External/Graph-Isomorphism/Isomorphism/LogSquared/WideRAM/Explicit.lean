module

public import Isomorphism.LogSquared.WideRAM.Round

@[expose] public section

/-!
# Compact second-pass implementation and the explicit-action corollary

Correctness of the induced reply is proved on every internal instance.
Only compact inputs use the execution and price guarantees. The same
second-pass solver serves all three explicit-action tags.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

variable (A : Family c w) (P : Projections c w) (f : Responses) (e : ℕ)

def reply (d : ℕ) (hd : 5 ≤ d) (j : Internal d) : j.Reply :=
  (round (A.use d hd) hd e (P.use d hd) (P.correct d hd) j).run
    (fun y : GI.Quartic.Second (params c w e) j => f d hd y.val)

theorem correct (hf : ∀ d hd (y : Faithful.Input d), y.Good (f d hd y))
    (d : ℕ) (hd : 5 ≤ d) (j : Internal d) :
    j.Good (reply A P f e d hd j) :=
  round_good (A.use d hd) hd e (P.use d hd) (P.correct d hd) j
    (fun y : GI.Quartic.Second (params c w e) j => f d hd y.val)
    (A.correct _ hd) (fun y _ => hf _ _ y.val)

theorem service (hf : ∀ d hd (y : Faithful.Input d), y.Good (f d hd y))
    (p : Projector P (k+1+1)) (q : FaithfulPort f (k+1+1))
    (h : WholeJob.Visible A P f e) :
    Nonempty (Explicit.Wire.Service k) := by
  obtain ⟨R,a,b,run⟩ := WholeJob.implement A P f e p q h
  refine ⟨R,a,b,reply A P f e,correct A P f e hf,?_⟩
  intro d hd j hj
  let x : WholeJob := ⟨d,hd,j,hj⟩
  have exec := run x
  rw [WholeJob.final,x.same] at exec
  exact exec

theorem explicit_actions (main : GI.CFSG)
    (hf : ∀ d hd (y : Faithful.Input d), y.Good (f d hd y))
    (p : Projector P (k+1+1+1)) (q : FaithfulPort f (k+1+1+1))
    (h : WholeJob.Visible A P f e) : Explicit.Uniform := by
  obtain ⟨S⟩ := service A P f e hf p q h
  exact Explicit.Wire.uniform main S

end GI.LogSquared.Wide.Wire
end
