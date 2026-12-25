module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Support
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Signed
public import Isomorphism.LogSquared.PrincipalRAM.Directions
public import Isomorphism.LogSquared.PrincipalRAM.Comparison

@[expose] public section

/-!
# The exact supporter test on a slot of a live entry

The paired algebra retains correlations between the two actions.
The kernel uses only differences of the selected slot. The final
zero test applies the requested projector on the leaf.
-/

noncomputable section

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}

theorem Fields.supported (h : Fields Γ u)
    (a : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i)))
    (j : ∀ i, Fin (u i).x.F.m) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit ((u i).scan.test (a i) (j i) = true)) :=
  h.entry.jointSupported h.leaf (fun i => (u i).original) (fun i => (u i).view)
    (fun i => (u i).task.leaf.source) (fun i => (u i).gamma) h.gamma h.ambient
    (fun i => (u i).directions (j i)) (h.directions j hj) a ha

theorem Fields.incident (h : Fields Γ u)
    (a : ∀ i, (u i).Label)
    (ha : Word Γ (fun i => (u i).projection (a i)))
    (p : ∀ i, Fin (u i).x.j.degree) (hp : Num Γ (fun i => (p i).val)) :
    Num Γ (fun i => bit ((u i).scan.test (a i) ((u i).x.F.owner (p i)) = true)) :=
  h.supported a ha (fun i => (u i).x.F.owner (p i)) (Layers.Visible.owner h.parts.1 p hp)

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
