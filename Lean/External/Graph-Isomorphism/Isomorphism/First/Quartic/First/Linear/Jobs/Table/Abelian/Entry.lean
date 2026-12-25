module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Padding

@[expose] public section

/-!
# Applying the lifted traversal to the adjusted primitive table

Two local charges surround the change of ambient presentation.
Removing them leaves exactly the enlarged traversal. Resizing
preserves the order and multiplicity of the requests.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

structure Case (r : Rates) (a : ℕ) where
  z : Scene r a
  h : IsMulCommutative z.factor.U

namespace Case

variable (c : Case r a)

abbrev y := Source.ofScene c.z c.h
abbrev level : SessionPort.Level :=
  ⟨c.z.d,c.z.s,c.z.G,c.z.R,Power.presentation c.z.R c.z.t 13,rfl,
    Prefix.rates (Prefix.baseRates r a) a,c.z.t,13,Power.size _ _ _,c.z.f,c.z.script⟩

def setup (rate : Rates) (f : Fixed.Replies c.level.W (Prefix.rates rate a) c.z.t)
    (script : (Prefix.rates rate a).Request c.level.W c.z.t → Script) : Ground r a where
  y := c.y
  s := c.z.s
  G := c.z.G
  R := c.level.W
  t := c.z.t
  H := c.z.carrier
  S := Power.scope c.z.y.scope c.z.t 13
  D := c.z.task.projection
  same := rfl
  target := rfl
  rate := rate
  f := f
  script := script

def withMerge (rate : Rates) (f : Fixed.Replies c.level.W (Prefix.rates rate a) c.z.t)
    (script : (Prefix.rates rate a).Request c.level.W c.z.t → Script)
    (M : Merge rate c.z.d) : Traversal.Start (c.setup rate f script) where
  p := ⟨c.z.degree,c.z.act,c.z.grid,c.z.y.restricted_small c.z.valid.2⟩
  hb := c.z.task.low_eq.le
  M := M.widen (Prefix.fee rate a)

abbrev ground := c.setup (Prefix.baseRates r a) c.level.changed c.level.inner.script
abbrev start : Traversal.Start c.ground := c.withMerge (Prefix.baseRates r a)
  c.level.changed c.level.inner.script c.z.merge

abbrev task : c.level.inner.Program (Answer c.z.carrier) := c.start.worker
abbrev raw := c.level.lift c.task
abbrev outer := c.z.affine c.h

def fee := c.y.prepared.price + c.z.t.measure c.z.R ^ (12+(Prefix.baseRates r a).operation)
def localFee := c.z.t.measure c.level.W ^ 2 * c.z.t.measure c.z.R ^ (Prefix.baseRates r a).operation

theorem work : c.outer = Query.charge c.fee (Query.charge c.localFee c.raw) := rfl

theorem log : c.outer.requests c.z.f = c.raw.requests c.z.f := by
  rw [c.work]
  rfl

theorem visible : c.z.x.visible c.outer = c.ground.wide.visible c.start.worker :=
  (congrArg (List.flatMap c.z.script) c.log).trans (c.level.visible c.task)

theorem output : c.z.response c.outer = c.ground.wide.out c.start.worker := by
  have e : c.outer.run c.z.f = c.raw.run c.z.f := by
    rw [c.work]
    rfl
  exact congrArg (Pullback.reply c.z.base.action) (e.trans (c.level.output c.task))

end Case


end GI.Quartic.TableRAM.Primitive.Abelian

