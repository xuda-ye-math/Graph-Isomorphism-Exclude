module

public import Isomorphism.LogSquared.RecoveryRAM.Visible
public import Isomorphism.LogSquared.RecoveryRAM.Descent
public import Isomorphism.LogSquared.CoreRAM.Uniform
public import GIReduce.LogSquared.Coordinates.LightSearch

@[expose] public section

/-! # A caller's leaf before the permutation-source estimate -/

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

/-- A deterministic chief scan has stopped at this positive simple leaf.
The caller's numerical slot witnesses are used only for the bound. -/
structure Leaf (k : ℕ) where
  d : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  s : ℕ
  P : Type
  [finite : Fintype P]
  [eqP : DecidableEq P]
  N : GI.Vector.Affine.Frame.{0,0,0} p P d
  act : N.G →* Perm s
  view : Affine.Descent.View N act
  D : N.Chief
  settled : Settled D
  δ : ℕ
  e : D.activeSlots → ℕ
  product_le : ∏ i, e i ≤ δ
  index_le : ∀ i, Simple.minIndex (D.movingType i) ≤ (e i ^ 2)^k

attribute [instance] Leaf.prime Leaf.finite Leaf.eqP

namespace Leaf

variable (x : Leaf k)

def chart : ChiefJob where
  d := x.d
  p := x.p
  s := x.s
  P := x.P
  N := x.N
  act := x.act
  view := x.view
  D := x.D
  main := main
  covers := c
  polar := pol
  size := Native.Nonmodular.radius x.N.dimension x.δ k
  dimension := Nat.le_add_right _ _
  slots := Native.Nonmodular.available x.D x.e x.product_le x.index_le

/-- Besides the degree header and the user's bound δ only the permutation
and module presentation are read. The chief series is recovered locally. -/
def body := header x.δ (Affine.packet x.act (Affine.Principal.zeroJob x.N))

end Leaf

open GI.RAM.First.Labels

theorem read {x : α → Leaf k} (h : Word Γ (fun i => expanded (x i).d (x i).body)) :
    ChartData Γ (fun i => (x i).chart main c pol) := by
  unfold expanded header Leaf.body at h
  obtain ⟨scale,r⟩ := readNat h
  obtain ⟨degree,r⟩ := readNat r
  obtain ⟨bound,w⟩ := readNat r
  have data := Affine.Data.read (M := fun i => (x i).N)
    (u := fun i => (x i).act) (x := fun i => Affine.Principal.zeroJob (x i).N) w
  exact ⟨degree,scale,data.dimension.add (Cap.fixed_power bound (2*k)),data,
    Affine.ChiefScan.survey data (fun i => (x i).view) Affine.ChiefScan.refine
      (fun i => (x i).D) (fun i => (x i).settled)⟩

end GI.LogSquared.Wide.Wire.LeafPlay
end
