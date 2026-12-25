module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Base

@[expose] public section

/-!
# Testing and generating normal endpoints

The atom and closure algorithms use the original ordered set of
points. Changing to the search view preserves every entry of every
generator list, including repetitions.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}

namespace Base

variable (h : Base (M := M) Γ u B)
include h

theorem search (l : ∀ i, List (M i).G) (hl : PermList Γ (fun i => (l i).map (u i))) :
    PermList Γ (fun i => (l i).map (Nonprincipal.searchView (h.numbered i)).act) := by
  apply Word.congr hl
  intro i
  simp only [Nonprincipal.search_act]

theorem perfect (U : ∀ i, (M i).NormalNode) (hu : PermList Γ (fun i => (U i).gens.map (u i))) :
    Num Γ (fun i => bit ((U i).group ≤ ((B i).derivedOver (M i).domain (U i)
      (M i).gens (M i).generated).group)) := by
  let w := fun i => Nonprincipal.searchView (h.numbered i)
  have ht := h.search _ hu
  have hw := Nonprincipal.derivedOver w (fun i => (M i).gens) (fun i => (M i).generated)
    B U h.degree (h.search _ h.ambient) (h.search _ h.lower) ht
  exact Nonprincipal.included w U _ h.degree ht hw

theorem pick (U : ∀ i, (M i).NormalNode) (lt : ∀ i, (B i).group < (U i).group)
    (hu : PermList Γ (fun i => (U i).gens.map (u i))) :
    Scan.Table Γ (fun i => u i ((B i).belowAtom (M i).domain (U i) (lt i)).val.val) := by
  let w := fun i => Nonprincipal.searchView (h.numbered i)
  apply Word.congr (Principal.belowAtom w B U lt h.degree (h.search _ h.lower) (h.search _ hu))
  intro i
  dsimp only [w]
  rw [Nonprincipal.search_act]

theorem grow (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    PermList Γ (fun i => ((B i).grow (M i).domain (M i).gens (M i).generated (g i)).gens.map
      (u i)) := by
  let w := fun i => Nonprincipal.searchView (h.numbered i)
  have ha : Scan.Table Γ (fun i => (w i).act (g i)) := by
    apply Word.congr hg
    intro i
    dsimp only [w]
    rw [Nonprincipal.search_act]
  apply Word.congr (Nonprincipal.grow w (fun i => (M i).gens) (fun i => (M i).generated)
    B g h.degree (h.search _ h.ambient) (h.search _ h.lower) ha)
  intro i
  dsimp only [w]
  rw [Nonprincipal.search_act]

end Base
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

