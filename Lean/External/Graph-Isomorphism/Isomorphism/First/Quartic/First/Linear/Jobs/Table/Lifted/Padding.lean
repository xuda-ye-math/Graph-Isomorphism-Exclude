module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Entry
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Padding

@[expose] public section

/-!
# Physical inputs after padding

The public generator list is extended by identities. The scope
itself keeps its old generators, the associated row permutations
and the restricted cells. This distinction lets the input and
output use the same coordinates through the full traversal.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

open GI.Quartic.TableRAM.Primitive

variable {α : Type} {Γ : Context α} {c : α → PrimitiveCase}

theorem Live.portion (live : Live Γ c) :
    Permit Γ (fun i => (c i).ground.place) (fun i => (c i).task) := by
  have route := (SessionPort.basic live).restrict
    (fun i => (c i).level.outer.used (c i).padded) (by
      intro i w hw
      change w ∈ (c i).solve.requests (c i).x.f
      rw [(c i).log]
      exact hw)
  exact (SessionPort.resize (b := fun i => (c i).level)
    (A := fun i => Answer (c i).aligned.acting) (fun i => (c i).task) route).plain

theorem profile_eq (x : PrimitiveCase) (z : x.Bundle) (h : x.Built z) :
    Affine.profile z.z.toState = Affine.profile (x.install z h).y.z.toState := rfl

theorem series_eq (x : PrimitiveCase) (z : x.Bundle) (h : x.Built z) :
    First.Quartic.series z.path = First.Quartic.series (x.installedPath z h) := rfl

namespace Known

variable (k : Known Γ c)
include k

theorem ambient : Base Γ (fun i => (c i).ground.x) := by
  have base := (read (x := fun i => (c i).x.session) k.input).1
  exact ⟨k.size,Primitive.Abelian.enlarge (fun i => (c i).x.R)
    (fun i => (c i).x.t) k.size k.measure base.gens⟩

theorem raw_image :
    PermList Γ (fun i => (c i).ground.raw.map (c i).ground.y.x.P.subtype) := by
  apply Word.congr k.action
  intro i
  exact congrArg (Codec.permutation _).list.put (c i).raw_action.symm

theorem ready : Cover.Ready Γ (fun i => (c i).install
    (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image) (c i).built) := by
  refine ⟨k.image_data,k.degree.add k.size,?_,
    ⟨k.size,k.home.gens,k.ambient.start⟩,k.raw_image⟩
  exact k.profile.congr fun i => profile_eq (c i) (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image) (c i).built

theorem seen : Cover.Seen Γ (fun i => (c i).initial) :=
  ⟨k.ready,k.arity,k.action,k.restriction⟩

theorem series : Word Γ (fun i => First.Quartic.series (c i).path) := by
  exact k.interval.congr fun i => series_eq (c i) (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image) (c i).built

end Known


end GI.Quartic.TableRAM.Lifted
