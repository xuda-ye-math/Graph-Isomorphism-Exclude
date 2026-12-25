module

public import Isomorphism.LogSquared.PerfectRAM.Restore
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Columns

@[expose] public section

/-! # The generator images acting on the set of seed orbits -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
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
abbrev projected := u.task.orbitNumbered u.s.x.F u.s.x.ht
abbrev quotientRows := u.task.orbitRows u.s.x.F u.w
theorem outer_eq (g : u.N.G) :
    u.quotientRows.action.toPerm (u.top.rangeRestrict g) = u.L.action.toPerm g := by
  apply Equiv.ext
  intro i
  rw [RightAction.toPerm_apply,RightAction.toPerm_apply,← map_inv]
  exact u.w.orbitTop_apply u.s.gamma (u.task.orbitProjection u.s.x.F) i g⁻¹

theorem outer_map :
    u.projected.gens.map u.quotientRows.action.toPerm = u.N.gens.map u.L.action.toPerm := by
  change (u.N.gens.map u.top.rangeRestrict).map _ = _
  rw [List.map_map]
  exact List.map_congr_left (fun g _ => u.outer_eq g)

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

theorem outer_map :
    PermList Γ (fun i => (u i).projected.gens.map (u i).quotientRows.action.toPerm) := by
  let l := fun i => (u i).N.gens
  let g := fun i y => Jobs.cover (u i).N y
  let k := fun i => (l i).length
  have n := Atom.Probe.count (l := l) (f := g) h.seed.perms
  have read := Atom.Probe.entries (l := l) (f := g) h.seed.perms h.seed.degree
  have image := (h.pull (Δ := Γ.bindFin k) Sigma.fst some (fun _ _ => rfl)).outer
    (fun z => (l z.1).get z.2) read
  have out := Atom.Probe.mapTables (l := l) (fun i g => (u i).L.action.toPerm g) n image
  apply Word.congr out
  intro i
  exact congrArg (Codec.permutation _).list.put (u i).outer_map.symm


end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
end
