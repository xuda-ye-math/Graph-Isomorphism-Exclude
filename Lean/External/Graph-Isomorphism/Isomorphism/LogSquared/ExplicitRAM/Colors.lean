module

public import Isomorphism.LogSquared.ExplicitRAM.Equal

@[expose] public section

/-!
# Random access to the explicitly given string colors

Each color carries a length field. Its data bits have no further tags.
The vector header is a separate count and is not itself a color.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}

open GI.Auxiliary.SingleExponential
open Restrict

def color := Coloring.bit.list

def colors (m : ℕ) := color.vector m

def symbol : Cursor where
  skip w := w.tail
  short w := by simp
  word h := (h.drop (Num.const _ 1)).congr (fun _ => List.drop_one)

theorem symbol_ok : symbol.Accepts Coloring.bit := by
  intro z t
  rfl

theorem colors_ok (m : ℕ) : symbol.list.list.Accepts (colors m) :=
  fun a t => symbol_ok.list.list (List.ofFn a) t

theorem colorAt {a : ∀ i, Fin (n i) → Bits} {r : ∀ i, Fin (n i)}
    (hw : Word Γ (fun i => (colors (n i)).put (a i))) (hr : Num Γ (fun i => (r i).val)) :
    Word Γ (fun i => color.put (a i (r i))) := by
  have h := symbol.list.many hw hr
  apply (before_word h (symbol.list.word h)).congr
  intro i
  have e := Skips.record (c := color) symbol_ok.list (a i) [] (r i)
  rw [List.append_nil] at e
  exact e

theorem compareColors {a b : α → Bits} (ha : Word Γ (fun i => color.put (a i)))
    (hb : Word Γ (fun i => color.put (b i))) :
    Num Γ (fun i => bit (a i = b i)) :=
  (equal ha hb).congr fun _ => congrArg bit (propext color.injective.eq_iff)

end GI.LogSquared.Explicit.Wire
end
