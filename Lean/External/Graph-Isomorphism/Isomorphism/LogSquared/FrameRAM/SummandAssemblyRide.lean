module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPanel

@[expose] public section

/-! # Restrict the forward map to the actual source group of a scalar comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
attribute [local instance] jointDefect_normal

structure Route where
  p : ℕ
  [prime : Fact p.Prime]
  limits : Limits
  panel : Panel limits
  Y : Type
  [finite : Fintype Y]
  [eqY : DecidableEq Y]
  B : Type
  G : Type
  [src : Group B]
  [dst : Group G]
  degree : ℕ
  act : B →* Perm degree
  faithful : Function.Injective act
  forth : B →* G
  marks : G →* Full panel.T Y
  marks_inj : Function.Injective marks
  solvable : ∀ {H : Type} [Group H] (f : H →* G),
    Group.IsSolvable (perm (marks.comp f)).toPerm.range
  order : RegularOrder panel.T Y

attribute [instance] Route.prime Route.finite Route.eqY Route.src Route.dst

abbrev Route.regular (w : Route) := w.order.action.comp w.marks
theorem Route.regular_inj (w : Route) : Function.Injective w.regular :=
  w.order.faithful.comp w.marks_inj

def Scene.route (v : Scene) : Route where
  p := v.src.p
  limits := v.limits
  panel := v.panel
  Y := Fin v.a.N
  B := v.a.B
  G := v.a.G
  degree := v.a.degree
  act := v.a.act
  faithful := v.a.faithful
  forth := v.a.forth
  marks := v.a.marks
  marks_inj := newLabels_injective v.a.tail
  solvable := by
    intro H _ f
    let _ := v.a.solvable
    exact newLabels_solvable v.a.tail f
  order := v.a.order

structure Ride where
  w : Route
  d : ℕ
  j : Passive.Cyclic (ZMod w.p) w.B d Unit
  bases : JobBases j
  scalar : scalarFibre j.task (w.forth.comp j.incl).rangeRestrict

namespace Ride
variable (r : Ride)
abbrev f := r.w.forth.comp r.j.incl
abbrev old := r.w.act.comp r.j.incl

def channel : Channel where
  G := r.j.H
  H := r.f.range
  m := r.w.degree
  n := r.w.order.degree
  p := r.old
  q := r.w.regular.comp r.f.range.subtype
  hp := r.w.faithful.comp r.j.injective
  hq := r.w.regular_inj.comp r.f.range.subtype_injective
  f := r.f.rangeRestrict
  onto := r.f.rangeRestrict_surjective
  s := r.j.seeds

def label : r.j.H →* Full r.w.panel.T (Fin r.w.degree) :=
  (1 : r.j.H →* (∀ i, r.w.panel.T i)).prod r.old

theorem label_inj : Function.Injective r.label := by
  intro g h e
  exact r.channel.hp (congrArg Prod.snd e)

/-- A copy of the local linear data on the joined permutation domain.
Only its Data and Solved predicates are used. -/
def before : Node where
  p := r.w.p
  Y := Fin r.w.degree
  z := r.w.limits
  v := ⟨r.w.panel,r.d,Unit,{
    H := r.j.H, incl := r.label, injective := r.label_inj, seeds := r.j.seeds,
    F := r.j.F, V := r.j.V, C := r.j.C, task := r.j.task,
    x := r.j.x, y := r.j.y, size := r.j.size, restore := r.j.restore }⟩
  B := ⟨_,_,_,r.bases.field,r.bases.coeff,r.bases.space⟩
  degree := r.w.degree
  act := r.old
  faithful := r.channel.hp

def job : Passive.Cyclic (ZMod r.w.p) (Full r.w.panel.T (r.w.Y)) r.d Unit where
  H := r.channel.H
  incl := r.w.marks.comp r.f.range.subtype
  injective := r.w.marks_inj.comp r.f.range.subtype_injective
  seeds := r.channel.seeds
  F := r.j.F
  V := r.j.V
  C := r.j.C
  task := throughImage r.j.task r.channel.f r.scalar r.channel.sectionAt
    r.channel.section_right r.channel.section_one
  x := r.j.x
  y := r.j.y
  size := r.j.size
  restore := fun _ => ()

def child : Node where
  p := r.w.p
  Y := r.w.Y
  z := r.w.limits
  v := ⟨r.w.panel,r.d,Unit,r.job⟩
  B := ⟨_,_,_,r.bases.field,r.bases.coeff,r.bases.space⟩
  degree := r.w.order.degree
  act := r.channel.q
  faithful := r.channel.hq

theorem solvable : Group.IsSolvable r.child.passiveImage := by
  exact r.w.solvable r.f.range.subtype

theorem exact : r.before.solutions = r.channel.f ⁻¹' r.child.solutions :=
  throughImage_set r.j.task r.channel.f r.scalar r.channel.sectionAt
    r.channel.section_right r.channel.section_one _ _
end Ride
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
