module

public import Isomorphism.LogSquared.LeafRAM.Rendered

@[expose] public section

/-! # Keeping the original word and restoring scalars after the last exchange -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

namespace Session
variable (x : Session k)

abbrev answer := (x.t.play main c pol).run x.f

theorem exact_table : answers (x.answer main c pol) = (x.t.table main c pol).solutions :=
  (Matching.solve_correct x.t.hint main x.t.hd (Nat.le_add_right _ _)
    (x.t.visible main c pol) x.f (fun j _ => x.ok j)).1

theorem projects : answers (x.answer main c pol) ⊆
    x.t.x.N.projectiveSet x.t.q.source x.t.q.target :=
  (x.exact_table main c pol).le.trans
    (Boundary.bounds (x.t.x.chart main c pol) x.t.q).2

def corrected := (adjust x.t.x.D.simple x.t.q (x.answer main c pol)).data

theorem good : x.t.q.Good (x.corrected main c pol) :=
  Boundary.correct (x.t.x.chart main c pol) x.t.q (x.answer main c pol)
    (x.exact_table main c pol)

def output := Solvable.reply x.t.x.act (x.corrected main c pol)

theorem render (build : RecoveryPlay.Renders) {z : α → Session k}
    (h : Word Γ (fun i => expanded (z i).t.x.d (z i).t.toCompare.packet)) :
    Plays Γ (fun i => (z i).log main c pol) (fun i => (z i).output main c pol) := by
  obtain ⟨data,l,r,_⟩ := Compare.readBoth main c pol (z := fun i => (z i).t.toCompare)
    (w := fun _ => []) h
  refine (serve main c pol build (x := z) h).finish ?_
  intro β e w
  exact Affine.Scalar.correction (data.data.reindex e) (fun i => (z (e i)).t.x.view)
    (fun i => (z (e i)).t.x.D.simple) (fun i => (z (e i)).t.q)
    (l.reindex e) (r.reindex e) (fun i => (z (e i)).answer main c pol)
    w (fun i => (z (e i)).projects main c pol)

def deck : Deck where
  d := x.t.x.d
  body := x.t.toCompare.packet
  log := x.log main c pol
  answer := x.output main c pol

theorem family_available {I : Type 1} (d : I → ℕ) (body : I → Bits)
    (log : I → Script) (out : I → Bits)
    (serve : ∀ {α : Type} {Γ : Formula.Context α} (x : α → I),
      Word Γ (fun i => expanded (d (x i)) (body (x i))) →
      Plays Γ (fun i => log (x i)) (fun i => out (x i))) :
    Deck.Available (fun y => ∃ i, (⟨d i,body i,log i,out i⟩ : Deck) = y) := by
  intro α Γ z h hw
  choose t ht using h
  have eq : z = fun i => ⟨d (t i),body (t i),log (t i),out (t i)⟩ :=
    funext fun i => (ht i).symm
  subst z
  exact serve t hw

theorem available (build : RecoveryPlay.Renders) (k : ℕ) :
    Deck.Available (fun y => ∃ z : Session k, z.deck main c pol = y) :=
  family_available (fun x : Session k => x.t.x.d) (fun x => x.t.toCompare.packet)
    (log main c pol) (output main c pol) (fun z h => render main c pol build (z := z) h)

end Session

end GI.LogSquared.Wide.Wire.LeafPlay
end
