module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Run
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Columns

@[expose] public section

/-!
# Projecting the restored matrix to the top group

The ambient action is used for recovering elements from their tables.
It is faithful on its displayed degree. The action submitted to the
next reduction is instead the top image with its original class bound.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic.Focus

def presentation {G : Type} [Group G] {m : ℕ} (u : G →* Perm m)
    (hu : Function.Injective u) (s : List G) (hs : listGroup s = ⊤) :
    Numbered m m G where
  action := u
  injective := hu
  gens := s
  generated := hs
  classBound := GammaHat.of_injective _ hu (GammaHat.perm (by simp))

namespace Source

variable (u : Source)

abbrev ambient := presentation (Jobs.cover u.N) u.N.numberedDomain.faithful u.N.gens u.N.generated
abbrev top := u.task.top u.s.x.F
abbrev projected := u.task.orbitNumbered u.s.x.F u.s.x.exact
abbrev quotientRows := u.task.orbitRows u.s.x.F u.w
abbrev projectedCell (f : u.Answers) :=
  u.task.orbitProjectCell u.s.x.F u.w u.s.x.exact (u.entries f)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


theorem quotientColumn : Column Γ (fun i => (u i).ambient) (fun i => (u i).top) :=
  ⟨h.seed.degree,h.basic.degree,h.seed.perms,h.basic.top⟩

theorem top_gens : PermList Γ (fun i =>
    (u i).projected.gens.map (u i).projected.action) := by
  apply Word.congr h.basic.top
  intro i
  dsimp only [Source.projected,Elementary.Task.orbitNumbered]
  rw [List.map_map]
  rfl

theorem projection (r : ∀ i, (u i).N.Raw)
    (hr : Word Γ (fun i => Solvable.reply (Jobs.cover (u i).N) (r i))) :
    Word Γ (fun i => Solvable.reply (u i).projected.action
      (Tables.shrink (u i).projected ((r i).map (GeneratorCoset.project (u i).top.rangeRestrict)))) := by
  apply Rows.Paired.shorten (fun i => (u i).projected) _ h.basic.degree
  exact Rows.Paired.project (fun i => (u i).projected.action)
    (fun i => (u i).top.rangeRestrict) (fun i => (u i).top)
    r (fun _ => rfl) (h.quotientColumn.change r hr)

theorem projected_cell (f : ∀ i, (u i).Answers)
    (M : Word Γ (fun i => (u i).gridWord (f i)))
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => Solvable.reply (u i).projected.action
      ((u i).projectedCell (f i) (a i) (b i))) :=
  h.projection (fun i => (u i).entries (f i) (a i) (b i)) (h.grid_cell f M a b ha hb)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

