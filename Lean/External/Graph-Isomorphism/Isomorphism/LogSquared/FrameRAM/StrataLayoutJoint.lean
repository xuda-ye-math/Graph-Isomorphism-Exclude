module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutDefects
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyColumns

@[expose] public section

/-! # Action on the common product without coordinates for the abstract image -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout

structure Junction where
  q : Board
  S : Type
  [group : Group S]
  [fin : Finite S]
  n : ℕ
  action : S →* Perm n
  faithful : Function.Injective action
  seeds : List S
  top : listGroup seeds = ⊤
  π : S →* q.Image
  onto : Function.Surjective π
  D : Type
  [aux : Group D]
  δ : S →* D
  M : ℕ
  layer : ImageLayer π δ q.p M

attribute [instance] Junction.group Junction.fin Junction.aux

namespace Junction
variable (b : Junction)

abbrev joint := bridge b.π b.q.imageMap
abbrev old := GI.LogSquared.Positions.Mixed.Passive.back b.π b.q.imageMap
abbrev next := forward b.π b.q.imageMap
abbrev extra := companion b.π b.δ b.q.imageMap

theorem ontoOld : Function.Surjective b.old :=
  back_onto b.π b.q.imageMap (inflate_onto _)

theorem ontoNext : Function.Surjective b.next :=
  forward_onto b.π b.q.imageMap b.onto

theorem inherited : ImageLayer b.next b.extra b.q.p b.M :=
  ImageLayer.lifted _ _ _ b.layer

abbrev degree := b.n + b.q.degree
abbrev together := (First.Lift.block b.n b.q.degree).comp (b.action.prodMap b.q.play)
abbrev act := b.together.comp b.joint.subtype

theorem injective : Function.Injective b.act :=
  (Node.Summand.Assembly.double b.action b.q.play b.faithful b.q.faithful).comp
    b.joint.subtype_injective

end Junction
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
