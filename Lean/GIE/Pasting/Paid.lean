module

public import GIE.Pasting.Write

@[expose] public section

/-! # Charging the product comparison and projection on the caller's actual input -/

noncomputable section
namespace GIE.Pasting

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Actions

namespace Entry

variable {ι : Type*} {s : ι → Bits} {d l : ℕ} (S : Backend.Tables l) (q : ι → Entry)

theorem product_routine
    (a : ∀ {α : Type} {Γ : Context α} (f : α → ι), Word Γ (fun i => s (f i)) →
      Visible Γ (fun i => q (f i))) :
    Routine d (fun i => (q i).t) s (fun i => Solvable.reply (q i).product.embedding
      (((q i).problem.result S).answer)) := by
  apply S.strings (fun i => (q i).product) (fun i => (q i).action)
    (fun i => color (q i).i (q i).P) (fun i => color (q i).j (q i).target)
  intro α Γ f w
  have u := a f w
  have n := u.group.degree
  exact ⟨present u.group u.localData,u.count.add (n.mul u.width),
    Actions.action u.group u.localData u.count (fun i => (q (f i)).ρ) u.actions,
    coloring (j := fun i => (q (f i)).i) n u.width u.count u.first u.left,
    coloring (j := fun i => (q (f i)).j) n u.width u.count u.second u.target⟩

theorem routine
    (a : ∀ {α : Type} {Γ : Context α} (f : α → ι), Word Γ (fun i => s (f i)) →
      Visible Γ (fun i => q (f i))) :
    Routine d (fun i => (q i).t) s (fun i => Solvable.reply (q i).D.embedding ((q i).reply S)) := by
  have h := product_routine (d := d+1) S q a
  apply (h.call s (Transform.refl s) (Transform.refl s)).post
  intro α Γ f w
  obtain ⟨x,y⟩ := readPair w
  have c := a f x
  let u i := q (f i)
  let z i := ((u i).problem.result S).answer
  have v := left_word (G := fun i => (u i).G) (H := fun i => (u i).K) (fun i => (u i).D.embedding) (fun i => (u i).E.embedding)
    z c.group.degree c.width y
  exact image_word (G := fun i => (u i).G) (H := fun i => (u i).G × (u i).K) (fun i => (u i).D.embedding) (fun i => MonoidHom.fst (u i).G (u i).K) z v

end Entry

end GIE.Pasting
