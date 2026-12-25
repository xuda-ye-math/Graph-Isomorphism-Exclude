module

public import Isomorphism.LogSquared.LeafRAM.Transport
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Zero

@[expose] public section

/-! # Homogeneous transport without nonzero-vector promises

Only the nonzero branch has a matching transcript. For two zero vectors
the output still contains generators on the original permutation domain.
-/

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

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback
open GI.RAM.First.Quartic.Inflation.Affine.Induced

structure Pair (k : ℕ) where
  x : Leaf k
  hd : 5 ≤ x.d
  bound : GammaHat x.d x.N.G
  v : x.N.V
  w : x.N.V

namespace Pair
variable {l : ℕ} (S : Explicit.Wire.Service (l+1)) (u : Pair k)

def singular := u.v = 0 ∨ u.w = 0

def ticket (h : ¬ u.singular) : Ticket k where
  x := u.x
  q := ⟨u.v,u.w,(not_or.mp h).1,(not_or.mp h).2⟩
  hd := u.hd
  bound := u.bound

def body :=
  Driver.frame u.x.body ++ (Driver.frame (Elimination.row u.x.N.coords.tests u.v) ++
    (Driver.frame (Elimination.row u.x.N.coords.tests u.w) ++ []))

def input := header u.x.d u.body

def solve : Script × u.x.N.Clipped :=
  if h : u.singular then ([],shortCut u.x.N u.v u.w)
  else
    let z := (u.ticket h).session S
    (z.log main c pol,⟨z.corrected main c pol,(z.good main c pol).2⟩)

theorem exactness :
    answers (u.solve main c pol S).2.data = {g | u.x.N.action.act g u.v = u.w} := by
  rw [solve]
  split
  next h =>
    have e := u.x.N.onePair_exact u.v u.w (fun _ => none) (by
      rw [Induced.singular _ (show u.v = 0 ∨ u.w = 0 from h)]
      intro q hq
      contradiction)
    rw [Induced.singular _ (show u.v = 0 ∨ u.w = 0 from h)] at e
    exact e
  next h =>
    dsimp only
    apply Eq.trans (((u.ticket h).session S).good main c pol).1
    rfl

def reply := Solvable.reply u.x.act (u.solve main c pol S).2.data

theorem output_regular (h : ¬ u.singular) :
    ((u.ticket h).session S).output main c pol = u.reply main c pol S := by
  rw [reply,solve,dite_eq_right h,Session.output]
  dsimp only
  rfl

theorem output_singular (h : u.singular) :
    Solvable.reply u.x.act (shortCut u.x.N u.v u.w).data = u.reply main c pol S := by
  rw [reply,solve,dite_eq_left h]

theorem play (build : RecoveryPlay.Renders) {z : α → Pair k}
    (h : Word Γ (fun i => expanded (z i).x.d (z i).body)) :
    Plays Γ (fun i => ((z i).solve main c pol S).1) (fun i => (z i).reply main c pol S) := by
  have raw := h
  unfold body at raw
  obtain ⟨t,w⟩ := fromFrame main c pol (x := fun i => (z i).x) raw
  obtain ⟨left,w⟩ := Fields.split w
  obtain ⟨right,_⟩ := Fields.split w
  let P := fun i => (z i).singular
  apply Plays.cases (P := P) (anyZero (M := fun i => (z i).x.N)
    (fun i => (z i).v) (fun i => (z i).w) left right)
  · let e := @Subtype.val α P
    have a := shortReply t.data (fun i => (z i).x.view)
      (fun i => (z i).v) (fun i => (z i).w) left right
    apply (Plays.done (a.reindex e)).congr
    · intro i; rw [solve,dite_eq_left i.2]
    intro i
    exact (z i.1).output_singular main c pol S i.2
  let e := @Subtype.val α (fun i => ¬ P i)
  let r := fun i : {i // ¬ P i} => ((z i.1).ticket i.2).session S
  apply (Session.render main c pol build (z := r) (h.reindex e)).congr
  · intro i; rw [solve,dite_eq_right i.2]
  intro i
  exact (z i.1).output_regular main c pol S i.2

end Pair

end GI.LogSquared.Wide.Wire.LeafPlay
end
