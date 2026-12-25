module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Grid
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Preparation

@[expose] public section

/-!
# Preparing the primitive image at the original degree

The projection records the full covering action. The image generator
list is compressed once more before the radical computation. Both
lists are retained in their respective order.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev rawImage := c.block.raw c.scope
abbrev image := c.block.task c.scope
abbrev proj := c.block.projection c.scope
theorem aut : GI.Simple.ExceptionalAut.{0} c.x.d Row.Enumeration.familyExponent := c.x.main.aut

abbrev prepared := Row.Enumeration.prepare (a := Row.Enumeration.familyExponent)
  (Row.seed 0) c.x.hd c.aut c.image
abbrev radical := c.prepared.z
abbrev interval := c.prepared.path

theorem raw_action : c.rawImage.gens.map c.rawImage.action =
    c.base.gens.map c.aligned.action.toPerm := by
  change (c.base.gens.map c.aligned.action.toPerm.rangeRestrict).map
    c.aligned.action.toPerm.range.subtype = _
  rw [List.map_map]
  rfl

theorem image_action : c.image.gens.map c.image.P.subtype =
    compressGenerators (c.base.gens.map c.aligned.action.toPerm) := by
  rw [← c.raw_action]
  exact Fibers.compress_map c.rawImage c.rawImage.gens

end PrimitiveCase

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : α → PrimitiveCase}

namespace Known

variable (k : Known Γ c)
include k

theorem image_data : First.Affine.Data Γ (fun i => (c i).image) := by
  have threshold : Num Γ (fun i => SplitWork.threshold (c i).image) :=
    (Cap.fixed_power k.price 14).mul (Cap.fixed_power k.measure 14)
  have raw := k.action.compressed k.arity
  exact ⟨⟨k.arity,threshold,Word.congr raw (fun i => congrArg
    (Codec.permutation _).list.put (c i).image_action.symm)⟩,k.degree,k.measure,k.price⟩

theorem profile :
    Word Γ (fun i => First.Affine.profile
      (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image).z.toState) := by
  by_cases hn : Nonempty α
  · obtain ⟨i⟩ := hn
    let aut : Primitive.Abelian.Family Row.Enumeration.familyExponent :=
      fun _ _ => (c i).x.main.aut
    exact Preparation.profile (a := Row.Enumeration.familyExponent) (d := fun i => (c i).x.d)
      (Row.seed 0) (fun i => (c i).x.hd) (fun i => (c i).aut)
      (fun i => (c i).image) aut k.image_data
  exact (Word.const Γ []).congr (fun i => (hn ⟨i⟩).elim)

theorem radical :
    Image.Given Γ (fun i => (c i).image) (fun i => (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image).z.base) :=
  (First.Affine.Refine.split_node (U := fun i => (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image).z.base) k.arity k.profile).1

theorem interval : Word Γ (fun i => First.Quartic.series
    (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image).path) :=
  Preparation.interval (a := Row.Enumeration.familyExponent) (d := fun i => (c i).x.d)
      (Row.seed 0) (fun i => (c i).x.hd) (fun i => (c i).aut)
    (fun i => (c i).image) k.image_data.toData k.profile

end Known

end GI.Quartic.TableRAM.Lifted
