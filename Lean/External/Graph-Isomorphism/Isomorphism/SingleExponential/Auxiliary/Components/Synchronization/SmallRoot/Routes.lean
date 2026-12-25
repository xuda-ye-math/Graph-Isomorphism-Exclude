module

public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Movement
public import Isomorphism.SingleExponential.Auxiliary.Operators.Routes

@[expose] public section

/-!
# A displayed deck as a family of routes

The representative stored at each deck row is the transporter to
that row from the unit coset. The action tables are read on the
original generators.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation GI.Auxiliary.SingleExponential.Components.Covering

variable {α : Type} {Γ : Context α} {s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {π : ∀ i, G i →* Perm (s i)} {D : ∀ i, Deck (G i)}

theorem Display.routes (h : Display Γ π D) (l : ∀ i, List (G i))
    (top : ∀ i, listGroup (l i) = ⊤) (hb : Num Γ (fun i => 2 ^ s i))
    (hl : PermList Γ (fun i => (l i).map (π i))) :
    AnchorRAM.Moving.Routes Γ π l (fun i => (D i).action) (fun i => (D i).rep) :=
  ⟨h.faithful,top,h.degree,hb,h.size,hl,h.shown.list h.degree l hl,
    ⟨fun g i hi => (h.weaken g).rep i hi⟩⟩

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
