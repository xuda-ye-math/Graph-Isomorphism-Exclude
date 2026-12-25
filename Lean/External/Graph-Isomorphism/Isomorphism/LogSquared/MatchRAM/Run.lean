module

public import Isomorphism.LogSquared.MatchRAM.Identify

@[expose] public section

/-! # Total comparison of a numbered input group and a computed central quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay

variable {a : α → Deck} {d : α → Presentation}
    {u : α → Format} {m : α → ℕ}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

variable (w : Ready Γ a) (v : CoordinateTable Γ u m d r)
include w v

theorem run :
    Num Γ (fun i => bit (((d i).table.run (a i).rows).isSome = true)) :=
  accepted w (ready v)

theorem output :
    Items Γ (fun i => pair (a i) (Deck.ofCover (d i)))
      (fun i => ((d i).table.run (a i).rows).getD []) := by
  let b := fun i => Deck.ofCover (d i)
  have q := ready v
  have g := graphs w q
  let f := fun i => (pair (a i) (b i)).block
  have empty : Word Γ (fun i => f i []) :=
    PermList.empty (Γ := Γ) (fun i => (a i).n+(b i).n)
  exact first_value (Γ := Γ) (X := fun i => List ((a i).G × (b i).G)) (l := relations a b) (f := f) g
    (fun i => Models.test (a i).rows (b i).rows) (fun _ => []) empty (checks w q)

theorem recover {s : ∀ i, List ((a i).G × Central (d i).G)}
    (h : ∀ i, (d i).table.run (a i).rows = some (s i)) :
    Items Γ (fun i => pair (a i) (Deck.ofCover (d i))) s :=
  identify (a := a) (b := fun i => Deck.ofCover (d i)) (s := fun i => s i) w (ready v) h

end GI.LogSquared.Wide.Wire.MatchPlay
end
