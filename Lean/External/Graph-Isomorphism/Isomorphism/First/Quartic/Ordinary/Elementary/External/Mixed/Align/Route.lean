module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Attempt

@[expose] public section

/-!
# Aligned and unaligned branches of a cell
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


open ShortRead

structure Route where
  b : Batch
  j : b.x.I
  q : GeneratorCoset b.x.N.L

namespace Route

variable (z : Route)

abbrev tail := z.b.x.N.η z.q.rep
abbrev aim := z.b.align z.j z.tail
abbrev probe := z.b.attempt z.j z.tail
abbrev accepts := z.b.admitted z.j z.tail

abbrev familyChoices := z.b.x.N.R.corrections z.b.x.N.D z.b.x.B.e
  z.b.x.N.a z.b.x.b z.b.x.N.x

abbrev ψ := z.b.x.N.A.projection z.b.x.N.η z.b.roll z.b.i
abbrev xs := z.b.x.N.R.listed z.b.I
abbrev reply := z.b.family.OrdinaryReply z.b.x.N.x z.ψ

abbrev targetSpan := (z.b.x.N.R.cyclic_spec (z.b.roll.atRow z.j) z.b.x.N.D z.b.x.b
  z.b.x.N.y).2.2

abbrev program := z.b.family.ordinaryScan z.b.x.N.x z.b.x.N.y z.familyChoices
  z.b.x.N.η z.b.x.N.R.recover z.ψ (z.b.roll.atRow_mem z.b.i) z.xs z.b.x.B.e
  z.b.x.N.a z.b.x.b z.b.rs (z.b.ts z.j) z.b.ys z.b.spans z.targetSpan z.q

theorem misses (e : z.aim = none) : z.program = .done none := by
  unfold program Family.ordinaryScan
  split
  · rfl
  rename_i h
  cases h.symm.trans e

end Route

structure Hit where
  z : Route
  m : z.b.M
  c : z.b.x.N.Cˣ
  win : z.aim = some (m,c)

namespace Hit

variable (u : Hit)

abbrev b := u.z.b
abbrev offset := u.m.val * u.z.tail

abbrev aligned := u.b.x.N.D.firstAlignment_some u.b.x.B.e u.b.x.N.a u.b.x.b u.b.rs
  (u.b.ts u.z.j) u.b.ys u.z.tail u.b.spans u.z.targetSpan u.win

abbrev target := u.b.family.goal u.b.x.N.x u.b.x.N.y u.b.x.N.η u.z.q u.m u.aligned

theorem moves : u.b.x.N.D.move u.offset u.c u.target.val = u.b.x.N.y :=
  alignedTarget_apply u.aligned _

abbrev ordinary := u.b.family.ordinary u.b.x.N.x u.z.familyChoices u.b.x.N.η
  u.b.x.N.R.recover u.z.ψ (u.b.roll.atRow_mem u.b.i) u.z.xs u.b.gs u.z.q u.m u.target

theorem program : u.z.program = u.ordinary := by
  unfold Route.program Family.ordinaryScan
  split
  · rename_i h
    cases h.symm.trans u.win
  · rename_i g v h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans u.win))
    rfl

end Hit

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

