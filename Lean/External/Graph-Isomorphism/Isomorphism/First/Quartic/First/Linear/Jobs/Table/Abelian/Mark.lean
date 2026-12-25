module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Letters
public import GIMachine.First.Affine.Single.Number.Result
public import GIMachine.First.Affine.Single.Branch
public import GIMachine.First.Affine.Single.Join

@[expose] public section

/-!
# A complete marking for one retained column

The natural case adds the sign action after the natural letters.
The numbered case uses the entire coordinate group. Selection of
the two cases is the existing visible order test.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {a : ℕ} (aut : Family a)

theorem letters : Affine.Single.LetterComputer aut where
  run {α} {Γ} z hz hs {n} τ hb p hn hp ht g hg := by
    let c : α → Natural.Column aut := fun i => ⟨z i,hs i,n i,τ i,hb i,p i⟩
    have h := Natural.data (c := c) hz hn hp ht
    have machine := Affine.Chart.Letters.computerWith Affine.Chart.Locate.candidatesComputer aut
    have first := Affine.Single.Letters.natural_marked machine z hz hs g hg τ hb p h.active
    have second := Affine.Single.Letters.signed_marked machine z hz hs g hg
    exact first.join second

variable {α : Type} {Γ : Context α}

theorem mark (r : Rates) (z : α → Affine.Chart.Job) (h : Affine.Chart.Input Γ z)
    {n : α → ℕ} (τ : ∀ i, RightAction (z i).x.P (Fin (n i)))
    (hb : ∀ i, (z i).B.group ≤ (τ i).toPerm.ker)
    (p : ∀ i, Fin (n i)) (hn : Num Γ n) (hp : Num Γ (fun i => (p i).val))
    (ht : PermList Γ (fun i => (z i).x.gens.map (τ i).toPerm))
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Affine.Single.Marked Γ (fun i => (((z i).column r aut).correct
      (τ i) (hb i) (p i) (z i).hd).toMarking) g :=
  Affine.Single.column r aut Affine.Chart.seed Affine.Single.number (letters aut)
    z h τ hb p hn hp ht g hg

end GI.Quartic.TableRAM.Primitive.Abelian

