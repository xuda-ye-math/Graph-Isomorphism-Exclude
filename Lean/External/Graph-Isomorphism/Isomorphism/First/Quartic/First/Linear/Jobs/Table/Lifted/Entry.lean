module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Tariff
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Resize

@[expose] public section

/-!
# Reindexing the primitive service through the padded presentation

The scope shares the same action on both sides of resizing. Its
reply can be read in the existing coordinates and the exact list
of leaf requests is forwarded by the level map.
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

namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev rate := Prefix.baseRates (Row.seed 0) Row.Enumeration.familyExponent

abbrev level : SessionPort.Level :=
  ⟨c.x.d+c.x.s,c.x.s,c.x.G,c.x.R,Power.presentation c.x.R c.x.t 13,rfl,
    rate,c.x.t,13,Power.size _ _ _,c.x.f,c.x.script⟩

def install (z : c.Bundle) (h : c.Built z) : Cover.Ground where
  y := c.source z h
  k := c.x.d+c.x.s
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

def initial : Cover.Board where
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
    Cover.Ground.chain,PrimitiveCase.rate,PrimitiveCase.fee,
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


end GI.Quartic.TableRAM.Lifted
