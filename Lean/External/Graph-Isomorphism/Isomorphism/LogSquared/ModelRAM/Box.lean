module

public import Isomorphism.LogSquared.ModelRAM.Code

@[expose] public section

/-! # Ordered parameter lists and the size cut -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

def box (t : ℕ) : List Parameter :=
  (List.range (width t + 1)).flatMap fun m =>
    (List.range (t^64 + 1)).flatMap fun p =>
      (List.range (width t + 1)).map fun a => Parameter.mk m p a

variable {t : α → ℕ}

theorem box_visible (n : Num Γ t) :
    Archive.Visible Γ (fun _ => code) (fun i => box (t i)) := by
  let m := fun i => width (t i) + 1
  let p := fun i : Σ i, Fin (m i) => (t i.1)^64 + 1
  let a := fun i : Σ i, Fin (p i) => m i.1.1
  have w : Num Γ m := (width_num n).add (Num.const Γ 1)
  have v : Num (Γ.bindFin m) p := ((Cap.fixed_power n 64).add (Num.const Γ 1)).liftFin m
  apply collect w (fun i d => (List.range (t i^64+1)).flatMap fun r =>
    (List.range (m i)).map fun e => Parameter.mk d r e)
  apply collect v (fun i r => (List.range (m i.1)).map fun e => Parameter.mk i.2.val r e)
  apply produce ((w.liftFin m).liftFin p) (fun i e => Parameter.mk i.1.2.val i.2.val e)
  exact encode (Γ := ((Γ.bindFin m).bindFin p).bindFin a) (b := fun i => ⟨i.1.1.2.val,i.1.2.val,i.2.val⟩)
    ⟨((Num.finIndex Γ m).liftFin p).liftFin a,
     (Num.finIndex _ p).liftFin a,Num.finIndex _ a⟩

theorem parameters_visible (n : Num Γ t) :
    Archive.Visible Γ (fun _ => code) (fun i => parameters (t i)) := by
  have w := box_visible n
  change Archive.Visible Γ (fun _ => code) (fun i => (box (t i)).filter (fun b => decide (Fits (t i) b)))
  refine w.filter (fun i b => decide (Fits (t i) b)) ?_
  let l := fun i => (box (t i)).length
  exact (fits (n.liftFin l) (parse (Γ := Γ.bindFin l) (b := fun i => (box (t i.1)).get i.2)
    w.entries)).congr fun _ => congrArg bit (propext decide_eq_true_iff).symm

end GI.LogSquared.Wide.Wire.ModelPlay
end
