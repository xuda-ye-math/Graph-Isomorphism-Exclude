module

public import Isomorphism.LogSquared.JointRAM.Frame

@[expose] public section

/-! # Sifting the extra labels before extending the split -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.JointPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Task
variable (z : Task)
abbrev extra := z.labels.extra
abbrev short := Labels.short z.extra
abbrev enlarged := Labels.enlarged z.x.R z.extra
abbrev split := Labels.extend z.x.S z.extra

end Task

theorem first_projection {G H K : Type} [Group G] [Group H] [Group K]
    (a : List G) (b : List H) (f : G →* K) :
    (productGenerators a b).map (f.comp (MonoidHom.fst G H)) =
      a.map f ++ b.map (fun _ => (1 : K)) := by
  simp [productGenerators,List.map_map,Function.comp_def]

namespace Visible
variable {z : α → Task} (v : Visible Γ z)
include v

theorem reduced : PermList Γ (fun i => (z i).short.gens.map (z i).extra.group.subtype) := by
  apply Word.congr (v.parsed.auxiliary.compressed v.parsed.points)
  intro i
  let N := Labels.numbered (z i).extra
  exact congrArg (Codec.permutation _).list.put (reduced_list N N.action N.injective).symm

theorem enlarged : PermList Γ (fun i => (z i).enlarged.gens.map (z i).enlarged.action) :=
  TableLocal.productList (fun i => (z i).x.R.action) (fun i => (z i).extra.group.subtype)
    (fun i => (z i).x.R.gens) (fun i => (z i).short.gens) v.data.size v.parsed.points
    v.data.origin.coords.gens v.reduced

theorem split : TableLocal.Given Γ (fun i => (z i).enlarged) (fun i => (z i).split) := by
  have h := v.data.origin.coords.split
  refine ⟨h.topSize,h.localSize.add v.parsed.points,?_,?_⟩
  · let l := fun i => (z i).short.gens
    have k := Atom.Probe.count (l := l) (f := fun i => (z i).extra.group.subtype) v.reduced
    have e := Atom.Probe.mapTables (l := l) (n := fun i => (z i).x.S.b) (fun _ _ => 1)
      k (Scan.Table.identity (h.topSize.liftFin (fun i => (l i).length)))
    exact Word.congr (h.top.append e) fun i => congrArg (Codec.permutation _).list.put
      (first_projection (z i).x.R.gens (l i) (z i).x.S.top).symm
  exact TableLocal.productList (fun i => (z i).x.S.localAction) (fun i => (z i).extra.group.subtype)
    (fun i => (z i).x.R.gens) (fun i => (z i).short.gens) h.localSize v.parsed.points
    h.small v.reduced

end Visible

end GI.LogSquared.Wide.Wire.JointPlay
end
