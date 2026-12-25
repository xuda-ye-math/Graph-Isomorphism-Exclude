module

public import Isomorphism.LogSquared.WideRAM.Explicit

@[expose] public section

/-!
# Semantic coupling to the same two-pass faithful driver

The whole-frame port receives the driver's actual answers. The
restriction to a faithful child therefore uses the same solver as
the first pass, with no second source of answer choices.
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

variable (A : Family c w) (P : Projections c w) (e : ℕ)
    (D : Direct (cutoff (params c w e).domains))

def passesAt (d : ℕ) (hd : 5 ≤ d) :=
  passes (A.use d hd) hd e (P.use d hd) (P.correct d hd)

theorem passes_correct (d : ℕ) (hd : 5 ≤ d) : (passesAt A P e d hd).Correct :=
  Wide.correct _ _ _ _ _ (A.correct d hd)

def responses : Responses := fun d hd x =>
  (((Pass.join (passesAt A P e d hd) hd).driver D (by omega)).solve x).answer

theorem responses_good (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d) :
    x.Good (responses A P e D d hd x) :=
  Expansion.correct D x (Pass.join (passesAt A P e d hd) hd) (by omega)
    (Pass.correct _ hd (passes_correct A P e d hd))

theorem same_reply (d : ℕ) (hd : 5 ≤ d) (j : Internal d) :
    reply A P (responses A P e D) e d hd j =
      Whole.reply (passesAt A P e d hd) hd D j := rfl

theorem installed (main : GI.CFSG)
    (p : Projector P (k+1+1+1)) (q : FaithfulPort (responses A P e D) (k+1+1+1))
    (h : WholeJob.Visible A P (responses A P e D) e) : Explicit.Uniform :=
  explicit_actions A P _ e main (responses_good A P e D) p q h

end GI.LogSquared.Wide.Wire
end
