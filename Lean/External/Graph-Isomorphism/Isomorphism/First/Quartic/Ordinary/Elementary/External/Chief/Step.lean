module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Inspect

@[expose] public section

/-!
# One executable advance of the chief chain
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}

variable (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (B : ∀ i, (M i).NormalNode)
    (hb : PermList Γ (fun i => (B i).gens.map (u i)))

include h v hb

theorem head (hp : ∀ i, (B i).group ≠ ⊤) :
    let y := fun i => (B i).oneStep (M i).domain (M i).gens (M i).generated (hp i)
    PermList Γ (fun i => (y i).upper.gens.map (u i)) ∧
      Scan.Table Γ (fun i => u i (y i).seed) := by
  let w := fun i => Nonprincipal.searchView (v i)
  have hg : PermList Γ (fun i => (M i).gens.map (w i).act) := by
    apply Word.congr h.perms
    intro i
    simp only [w,Nonprincipal.search_act]
  have ht : Nonprincipal.Given Γ w B := by
    apply Word.congr hb
    intro i
    simp only [w,Nonprincipal.search_act]
  have hw := Nonprincipal.oneStep w (fun i => (M i).gens) (fun i => (M i).generated)
    B hp h.degree hg ht
  constructor
  · apply Word.congr hw.1
    intro i
    simp only [w,Nonprincipal.search_act]
  apply Word.congr hw.2
  intro i
  simp only [w,Nonprincipal.search_act]

theorem refined (refines : Refines) (hp : ∀ i, (B i).group ≠ ⊤) :
    PermList Γ (fun i => (nextNode (B i) (hp i)).gens.map (u i)) := by
  obtain ⟨hu,he⟩ := head h v B hb hp
  exact refines v h.degree h.perms B (fun i =>
    (B i).oneStep (M i).domain (M i).gens (M i).generated (hp i)) hb hu he

theorem step (refines : Refines) :
    PermList Γ (fun i => (advance (hs i) (hn i) (B i)).gens.map (u i)) := by
  refine cases_word (growing h v hs hn B hb) ?_ ?_
  · let e := @Subtype.val α (fun i => grows (hs i) (hn i) (B i))
    have a := refined (h.reindex e) (fun i => v (e i)) (fun i => B (e i))
      (Word.reindex hb e) refines (fun i => i.property.2)
    apply Word.congr a
    intro i
    simp only [advance,dite_eq_left i.property,e]
  apply Word.congr (Word.reindex hb Subtype.val)
  intro i
  simp only [advance,dite_eq_right i.property,Function.comp_def]

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
