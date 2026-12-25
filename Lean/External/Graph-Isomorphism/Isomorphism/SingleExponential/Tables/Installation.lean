module

public import Isomorphism.SingleExponential.Tables.Image

@[expose] public section

/-!
# The radical profile of an overflowing primitive image

The covering presentation does not affect the order locator. Its
radical is determined by the image and its actual degree. The local
area allowance is computed for each orbit in the traversal.
-/

noncomputable section

namespace GI.Quartic.TableRAM.SingleExponential

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

section

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev Bundle := Row.Enumeration.Prepared c.image Row.Enumeration.familyExponent

abbrev Built (z : c.Bundle) :=
  ∀ F : Primitive.Abelian.Family Row.Enumeration.familyExponent,
    z.z = Affine.result (Row.seed 0) F c.x.hd c.image

theorem built : c.Built (Row.Enumeration.prepare (Row.seed 0) c.x.hd c.aut c.image) := Lifted.Preparation.result (Row.seed 0) c.x.hd c.aut c.image

def source (z : c.Bundle) (h : c.Built z) : Lifted.Cover.Source where
  d := c.x.d
  hd := c.x.hd
  x := c.image
  main := c.x.main
  z := z.z
  computed := h

end PrimitiveCase

end

/-!
## Reindexing the primitive service through the padded presentation

The scope shares the same action on both sides of resizing. Its
reply can be read in the existing coordinates and the exact list
of leaf requests is forwarded by the level map.
-/

section

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

open GI.Quartic.TableRAM.Primitive

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev rate := Prefix.baseRates (Row.seed 0) Row.Enumeration.familyExponent

abbrev level : SessionPort.Level :=
  ⟨c.x.k,c.x.s,c.x.G,c.x.R,Power.presentation c.x.R c.x.t 13,rfl,
    rate,c.x.t,13,Power.size _ _ _,c.x.f,c.x.script⟩

def install (z : c.Bundle) (h : c.Built z) : Lifted.Cover.Ground where
  y := c.source z h
  k := c.x.k
  hk := c.x.hk
  s := c.x.s
  G := c.x.G
  R := c.level.W
  t := c.x.t
  H := c.aligned.acting
  S := Power.scope c.scope c.x.t 13
  D := c.proj
  same := rfl
  target := rfl
  rate := rate
  f := c.level.changed
  script := c.level.inner.script

def installedPath (z : c.Bundle) (h : c.Built z) : (c.install z h).Path := z.path

abbrev ground := c.install (Row.Enumeration.prepare (Row.seed 0) c.x.hd c.aut c.image) c.built

def initial : Lifted.Cover.Board where
  z := c.ground
  n := c.block.b
  τ := c.block.action
  c := c.cell
  small := c.aligned.restricted_small c.root c.z.t.board.small

abbrev path := c.installedPath (Row.Enumeration.prepare (Row.seed 0) c.x.hd c.aut c.image) c.built

abbrev task : c.level.inner.Program (Answer c.aligned.acting) :=
  (c.install (Row.Enumeration.prepare (Row.seed 0) c.x.hd c.aut c.image) c.built).chain c.path c.block.action (c.block.fixed c.scope) c.cell

abbrev padded := c.level.lift c.task
abbrev fee := Row.Enumeration.setup (Row.seed 0) c.scope c.x.t c.block (Row.Enumeration.prepare (Row.seed 0) c.x.hd c.aut c.image)

theorem work : c.solve = Query.charge c.fee c.padded := by
  simp only [solve,Row.Enumeration.primitive,Row.Enumeration.traversal,padded,task,install,source,level,path,installedPath,
    Lifted.Cover.Ground.chain,PrimitiveCase.rate,PrimitiveCase.fee,
    PrimitiveCase.image,PrimitiveCase.proj,SessionPort.Level.lift]

theorem log : c.solve.requests c.x.f = c.padded.requests c.x.f := by
  rw [c.work,Query.requests]

theorem visible : c.place.visible c.solve = c.ground.place.visible c.task :=
  (congrArg (List.flatMap c.x.script) c.log).trans (c.level.visible c.task)

theorem output : c.place.out c.solve = c.ground.place.out c.task := by
  have e : c.solve.run c.x.f = c.padded.run c.x.f := by
    rw [c.work,Query.run]
  exact congrArg (Pullback.reply c.base.action) (e.trans (c.level.output c.task))

end PrimitiveCase

end

/-!
## Physical inputs after padding

The public generator list is extended by identities. The scope
itself keeps its old generators, the associated row permutations
and the restricted cells. This distinction lets the input and
output use the same coordinates through the full traversal.
-/

section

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

theorem ready : Lifted.Cover.Ready Γ (fun i => (c i).install
    (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image) (c i).built) := by
  refine ⟨k.image_data,k.label,?_,
    ⟨k.size,k.home.gens,k.ambient.start⟩,k.raw_image⟩
  exact k.profile.congr fun i => profile_eq (c i) (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image) (c i).built

theorem seen : Lifted.Cover.Seen Γ (fun i => (c i).initial) :=
  ⟨k.ready,k.arity,k.action,k.restriction⟩

theorem series : Word Γ (fun i => First.Quartic.series (c i).path) := by
  exact k.interval.congr fun i => series_eq (c i) (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image) (c i).built

end Known

end

/-!
## Executing the lifted table program

All calls on an overflowing image now have their original output
and ordered dialogue. The earlier decomposition therefore yields
a solver for every visible table, using the class bound, the actual label and
the request scale supplied outside the packet.
-/

section

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

theorem Known.task {α : Type} {Γ : Context α} {c : α → PrimitiveCase}
    (k : Known Γ c) (live : Live Γ c) :
    RunsAt Γ (fun i => (c i).ground.place) (fun i => (c i).task) := by
  exact Lifted.Cover.begin (z := fun i => (c i).install
    (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image) (c i).built)
    (n := fun i => (c i).block.b)
    (fun i => (c i).block.action) (fun i => (c i).cell) (fun i => (c i).initial.small)
    (fun i => (c i).path) (fun i => (c i).block.fixed (c i).scope)
    k.seen k.series live.portion

theorem large : Large := by
  intro α Γ c k live
  exact Plays.congr (k.task live) (fun i => (c i).visible.symm) (fun i => (c i).output.symm)

theorem computes : Computes := Large.computes large

end

end GI.Quartic.TableRAM.SingleExponential
