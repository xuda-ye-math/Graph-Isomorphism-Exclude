module

public import Isomorphism.First.Quartic.Ordinary.RowWalk.Budget
public import Isomorphism.First.Quartic.Ordinary.RowWalk.Turn

@[expose] public section

/-!
# Executing and replaying all rooted turns

The fold stores the encoded coset and the residual answer tape.
It never consults a future answer. On a blocked turn the same
state reproduces the pending question.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers


namespace Walk

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {w : α → Job r}
    {i : ∀ b, Fin (w b).k} {c : ∀ b, Fin (w b).n → Bool}

namespace Known

variable (h : Known Γ w) (hi : Num Γ (fun b => (i b).val))
    (hc : Word Γ (fun b => List.ofFn (c b)))
include h hi hc

theorem step :
    Fold.Turn Γ (fun b => (w b).k)
      (fun b j => (w b).x.log ((w b).turn (i b) (c b) j.val))
      (fun b => (w b).state (i b) (c b)) := by
  intro β Δ e inc j hj hw
  have result := (h.pull e inc).turn (i := fun b => i (e b)) (c := fun b => c (e b))
    (hi.weaken inc) (hc.weaken inc) hj hw
  exact result.congr (fun _ => rfl) (fun b => (w (e b)).advance _ _ _)

theorem run :
    Plays Γ (fun b => (w b).x.log ((w b).R.walk (i b) (c b) (w b).k))
      (fun b => (w b).state (i b) (c b) (w b).k) := by
  have result := Plays.fold (u := fun b => (w b).state (i b) (c b))
    (p := fun b j => (w b).x.log ((w b).turn (i b) (c b) j.val))
    (h.initial (c := c) hi) h.data.rowCount (h.step hi hc) h.budget
    (fun b j _ => (w b).storage _ _ j)
  exact result.congr (fun b => (w b).trace _ _ _) (fun _ => rfl)

end Known
end Walk
end GI.Quartic.OrdinaryRAM.Regular.RowFocus

