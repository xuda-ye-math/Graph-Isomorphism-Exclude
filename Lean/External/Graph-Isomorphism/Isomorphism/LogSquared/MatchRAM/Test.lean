module

public import Isomorphism.LogSquared.MatchRAM.Check

@[expose] public section

/-! # Checking all three conditions of the model comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck} {x y : ∀ i, (a i).G} {l : ∀ i, List (a i).G}
variable {p : ∀ i, (a i).G × (b i).G} {s : ∀ i, List ((a i).G × (b i).G)}

theorem multiplicative (w : Ready Γ a) (v : Ready Γ b)
    (r : Items Γ (fun i => pair (a i) (b i)) s) :
    Num Γ (fun i => bit (∀ x y, Models.read (s i) (x*y) =
      Models.read (s i) x * Models.read (s i) y)) := by
  apply w.all
  let n := size a
  apply (w.lift n).all
  let m := fun z : AtRow a => n z.1
  have d := (w.lift n).lift m
  have e := (v.lift n).lift m
  have g := (r.lift n).lift m
  have x := w.row.lift m
  have y := (w.lift n).row
  have h := lookup d e g (x.mul y d)
  exact h.eq ((lookup d e g x).mul (lookup d e g y) e) e

theorem test (w : Ready Γ a) (v : Ready Γ b)
    (r : Items Γ (fun i => pair (a i) (b i)) s) :
    Num Γ (fun i => bit (Models.test (a i).rows (b i).rows (s i) = true)) := by
  apply (bit_and (bit_and (forward w v r) (reverse w v r)) (multiplicative w v r)).congr
  intro i
  simp only [Models.test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    (a i).all,(b i).all,forall_const]

end GI.LogSquared.Wide.Wire.MatchPlay
end
