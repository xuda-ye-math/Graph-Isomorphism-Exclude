module

public import GIMachine.First.Atom.Result
public import Isomorphism.LogSquared.RelativeRAM.Table.Primitive

@[expose] public section

/-! # Finding the normal piece from the actual row generators -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (columns)
open Factors.FirstLayer
variable {α : Type} {Γ : Formula.Context α} {p : α → Problem}
    {main : GI.CFSG} {r : Rates}

namespace Problem
variable (u : Problem)
abbrev first := piece u.x.D u.ρ u.hp
abbrev abelian := IsMulCommutative u.first.sub

def view : Atom.View where
  G := u.ρ.toPerm.range
  X := Fin u.n
  D := points u.ρ
  n := u.n
  e := Equiv.refl _
  order := List.map_id _

def search : Atom.Extract.Task where
  v := u.view
  nontrivial := Factors.FirstLayer.nontrivial u.ρ u.hp
  gens := u.x.D.base.gens.map u.ρ.toPerm.rangeRestrict
  generates := by
    change listGroup (u.x.D.base.gens.map u.ρ.toPerm.rangeRestrict) = ⊤
    rw [listGroup_map,u.x.D.base.generated,Subgroup.map_top_of_surjective _
      u.ρ.toPerm.rangeRestrict_surjective]

theorem action (g : u.ρ.toPerm.range) : u.view.act g = g.val := by
  change (points u.ρ).ρ.toPerm g = g.val
  rw [points,RightAction.toPerm_ofPerm]
  rfl

theorem search_eq : u.search.word =
    (Codec.permutation u.n).list.put (u.x.D.base.gens.map u.ρ.toPerm) := by
  change (Codec.permutation u.n).list.put
    ((u.x.D.base.gens.map u.ρ.toPerm.rangeRestrict).map u.view.act) = _
  erw [List.map_map]
  apply congrArg
  exact List.map_congr_left fun g _ => u.action (u.ρ.toPerm.rangeRestrict g)

end Problem

namespace Known
variable (k : Known Γ p)
include k

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Known Δ (fun i => p (e i)) :=
  ⟨k.coords.pull inc,k.wire.pull inc,k.degree.weaken inc,k.scale.weaken inc,
    k.width.weaken inc,k.capacity.weaken inc,k.rows.weaken inc,k.cols.pull e inc.port inc.value,
    k.grid.weaken inc⟩

theorem action : PermList Γ (fun i => (p i).x.D.base.gens.map (p i).ρ.toPerm) := by
  apply Word.congr (First.Direct.Extension.right k.coords.size k.rows k.cols)
  intro i
  simp only [Graph.FirstPlans.Frame.Layers.columns,List.map_map]
  rfl

theorem search : Word Γ (fun i => (p i).search.word) :=
  Word.congr k.action (fun i => (p i).search_eq.symm)

theorem test : Num Γ (fun i => bit (p i).abelian) := by
  apply (Atom.Extract.Task.abelian Atom.pieces (fun i => (p i).search) k.rows k.search).congr
  intro i
  exact congrArg bit (propext (p i).first.abelian_iff)

end Known

end GI.LogSquared.Wide.Wire.RelativeRun
end
