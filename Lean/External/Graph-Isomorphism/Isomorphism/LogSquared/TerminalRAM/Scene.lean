module

public import Isomorphism.LogSquared.VectorRAM.Read
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Index

@[expose] public section

/-! # The lift list determines the small-index test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide.Wire.Payload (Host)
open GI.LogSquared.Wide.VectorEntry.Carrier (atJob pairQuery)
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire.Payload.Motion (Leaf)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Faithful.Ordinary.Frame.Quartic

structure Scene (e : ℕ) where
  a : Host e
  leaf : Leaf a

namespace Scene
variable {e : ℕ} (x : Scene e)

abbrev d := x.a.x.d
abbrev hd := x.a.x.hd
abbrev y := x.leaf.v
abbrev parent := x.leaf.q
abbrev N := x.y.frame
abbrev pair := x.y.pair
abbrev S : x.y.problem.LiftList x.leaf.core.1 := x.leaf.core.2
abbrev size := VectorEntry.size x.a.x.j e
abbrev reps := Threshold.representatives x.S.gens x.size
abbrev merged (h : x.reps ≠ []) :=
  (Threshold.merge x.S.gens x.S.solvable_restriction x.pair h).answer
abbrev smallWord (h : x.reps ≠ []) := vectorReply x.N (x.merged h)
end Scene

variable {α : Type} {e : ℕ}

structure Header (Γ : Context α) (x : α → Scene e) : Prop where
  five : ∀ i, 5 ≤ (x i).d
  live : ∀ i, ¬(x i).parent.trivial
  degree : Num Γ (fun i => (x i).d)
  scale : Num Γ (fun i => (Scales.mk (x i).d).P)
  data : Jobs.Transport.Data Γ (fun i => (x i).parent)

structure Input (Γ : Context α) (x : α → Scene e) : Prop where
  core : Header Γ x
  lifts : PermList Γ (fun i => (x i).S.gens.map (cover (x i).N))

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideEnd
end
