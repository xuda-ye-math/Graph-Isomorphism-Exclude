module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Generators

@[expose] public section

/-!
# Discarding the position prefix before paired sifting
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open GI.Faithful ShortRead EqualizerRAM

private theorem same_number {P : Type} {l t : List P} (h : l = t)
    (u : P ≃ Fin l.length) (v : P ≃ Fin t.length)
    (hu : ∀ i, u.symm i = l.get i) (hv : ∀ i, v.symm i = t.get i)
    (g : Equiv.Perm P) :
    (Codec.permutation l.length).put (u.permCongrHom g) =
    (Codec.permutation t.length).put (v.permCongrHom g) := by
  subst t
  have e : u.symm = v.symm := Equiv.ext fun i => (hu i).trans (hv i).symm
  rw [show u = v from congrArg Equiv.symm e]

namespace Cell

variable (x : Cell)

abbrev prefixAct := (Ordered.outer x.Y.action x.R.positionsDomain).comp
  x.D.map.range.subtype
abbrev suffixAct := (back x.R.domain x.v).comp x.D.map.range.subtype

theorem points_eq : x.node.points = x.order.points :=
  List.dedup_eq_self.mpr x.order.distinct

theorem encoded (g : x.D.map.range) :
    (Codec.permutation x.points).put (x.suffixAct g) =
    (Codec.permutation x.node.points.length).put (x.node.representation g) :=
  same_number x.points_eq.symm x.v x.node.number (fun _ => rfl) (fun _ => rfl)
    (x.R.domain.action.toPerm g.val)

end Cell

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}

namespace Roster

variable (d : Roster Γ x)
include d

theorem size : Num Γ (fun i => (x i).node.points.length) :=
  d.points.congr fun i => congrArg List.length (x i).points_eq.symm

theorem convert : Convert Γ (fun i => (x i).act) (fun i => (x i).node.representation) := by
  refine ⟨d.positions.add d.points,?_⟩
  intro β Δ e k he g hg
  have w := Slots.suffix (p := fun i => (x (e i)).prefixAct (g i))
    (s := fun i => (x (e i)).suffixAct (g i)) (d.positions.pull e k he)
    (d.points.pull e k he) hg
  exact Word.congr w fun i => (x (e i)).encoded (g i)

theorem projected : PermList Γ (fun i =>
    (x i).D.gens.map ((x i).node.representation.comp (x i).D.φ)) := by
  have r := d.convert.list (fun i => (x i).R.actual) d.actual
  exact Word.congr r fun i => congrArg (Codec.permutation _).list.put List.map_map

end Roster

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

