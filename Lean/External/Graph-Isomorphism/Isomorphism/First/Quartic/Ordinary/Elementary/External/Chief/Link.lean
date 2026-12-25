module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Search
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Seed

@[expose] public section

/-!
# Computing section tests and the chosen seed over a visible denominator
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
    (B : ∀ i, (M i).NormalNode)
    (hb : PermList Γ (fun i => (B i).gens.map (u i)))


include h v hb

theorem perfect (U : ∀ i, (M i).NormalNode)
    (hu : PermList Γ (fun i => (U i).gens.map (u i))) :
    Num Γ (fun i => bit (perfectHead (B i) (U i))) := by
  let w := fun i => Nonprincipal.searchView (v i)
  have hg : PermList Γ (fun i => (M i).gens.map (w i).act) := by
    apply Word.congr h.perms
    intro i
    simp only [w,Nonprincipal.search_act]
  have ht : Nonprincipal.Given Γ w B := by
    apply Word.congr hb
    intro i
    simp only [w,Nonprincipal.search_act]
  have hs : Nonprincipal.Given Γ w U := by
    apply Word.congr hu
    intro i
    simp only [w,Nonprincipal.search_act]
  have hw := Nonprincipal.derivedOver w (fun i => (M i).gens) (fun i => (M i).generated)
    B U h.degree hg ht hs
  exact Nonprincipal.included w U _ h.degree hs hw

theorem oneSeed (hp : ∀ i, (B i).group ≠ ⊤) :
    Scan.Table Γ (fun i => u i (seedAt (B i))) := by
  let y := fun i => (B i).oneStep (M i).domain (M i).gens (M i).generated (hp i)
  obtain ⟨hl,he⟩ := head h v B hb hp
  refine cases_word (perfect h v B hb (fun i => (y i).upper) hl) ?_ ?_
  · apply Word.congr (Word.reindex he Subtype.val)
    intro i
    simp only [Function.comp_def,seedAt,dite_eq_left (hp i.val),seed_test,
      show perfectHead (B i.val) (y i.val).upper from i.property,↓reduceIte,y]
  apply Word.congr (Scan.Table.identity (h.degree.reindex Subtype.val))
  intro i
  have ht : ¬perfectHead (B i.val) (y i.val).upper := i.property
  simp only [Function.comp_def,seedAt,dite_eq_left (hp i.val),seed_test,ht,↓reduceIte,y,map_one]


end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
