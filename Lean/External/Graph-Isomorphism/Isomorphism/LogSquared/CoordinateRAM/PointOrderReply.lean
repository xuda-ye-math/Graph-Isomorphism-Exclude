module

public import Isomorphism.LogSquared.CoordinateRAM.PointOrderTable

@[expose] public section

/-! # Recompute a prescribed coset answer from any correct presentation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace Presentation
open Atom GI.Service.Domain.Ordered
variable (v : α → View) (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X)
    (u : ∀ a, (v a).G)

variable (r : ∀ a, Option (GeneratorCoset (v a).G))

theorem normalize (hn : Num Γ (fun a => (v a).n))
    (hr : Word Γ (fun a => Solvable.reply (v a).act (r a))) :
    Word Γ (fun a => Solvable.reply (v a).act ((r a).map (normal (v a).D))) := by
  have empty := Solvable.absent (fun a => (v a).act) r hr
  obtain ⟨hs,hu⟩ := Solvable.parts (fun a => (v a).act) r hn hr
  let t := fun a => Solvable.generators (r a)
  have h := generators v t hn hs
  have w := minimum v t (fun a => Solvable.representative (r a)) hn hs hu
  apply (Word.iteEq empty (Num.const Γ 1) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append h w))).congr
  intro a
  dsimp only [t]
  cases r a with
  | none => rw [ite_eq_left (bit_true rfl)]; rfl
  | some b =>
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none b))]
    rfl

open GI.LogSquared.Positions.Mixed GI.FiniteAlgebra.Transport
variable [∀ a, Finite (v a).G] {L : ∀ a, Set (v a).G}

theorem reconstruct (t : ∀ a, Stack.Reply (L a))
    (hn : Num Γ (fun a => (v a).n))
    (hr : Word Γ (fun a => Solvable.reply (v a).act (r a)))
    (ok : ∀ a, answers (r a) = L a) :
    Word Γ (fun a => Solvable.reply (v a).act (reply (v a).D (t a)).answer) := by
  apply (normalize v r hn hr).congr
  intro a
  exact congrArg (Solvable.reply (v a).act)
    (GI.Service.Domain.Ordered.map_eq (v a).D ((ok a).trans (t a).sound.symm))

end Presentation

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
