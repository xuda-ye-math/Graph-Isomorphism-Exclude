module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Select
public import GIMachine.Quartic.Affine.Twisted.Complete
public import GIMachine.Quartic.Affine.Principal.Record
public import Isomorphism.LogSquared.CoreRAM.Polynomial

@[expose] public section

/-! # An arbitrary finite linear action without a composition-factor restriction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ModuleTest

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open scoped _root_.Classical

/-- The group is semantic. Only its generating matrices, in the supplied
coordinate system over the prime field, are relevant to this problem. -/
structure Action where
  p : ℕ
  [prime : Fact p.Prime]
  G : Type
  [group : Group G]
  [finite : Fintype G]
  V : Type
  [add : AddCommGroup V]
  [space : Module (ZMod p) V]
  [finiteV : Finite V]
  gens : List G
  generated : listGroup gens = ⊤
  linear : LinearRight (ZMod p) G V
  coords : Coordinates (ZMod p) V

attribute [instance] Action.prime Action.group Action.finite Action.add Action.space Action.finiteV

namespace Action

variable (x : Action)

def regular := MulAction.toPermHom x.G x.G

theorem faithful : Function.Injective x.regular := by
  intro g h e
  have a := DFunLike.congr_fun e (1 : x.G)
  change g * 1 = h * 1 at a
  simpa using a

theorem bounded : GammaHat (Fintype.card x.G) x.linear.left.range := by
  have e : EmbedsSym (Fintype.card x.G) x.G :=
    ⟨(Fintype.equivFin x.G).permCongrHom.toMonoidHom.comp x.regular,
      (Fintype.equivFin x.G).permCongrHom.injective.comp x.faithful⟩
  exact GammaHat.of_surjective _ x.linear.left.rangeRestrict_surjective e.gammaHat

/-- A regular action discharges the bookkeeping in the affine data type.
No part of its table is computed, transmitted or needed by the selector. -/
def frame : GI.Vector.Affine.Frame.{0,0,0} x.p x.G (Fintype.card x.G) where
  G := x.G
  V := x.V
  π := RightAction.ofPerm x.regular
  faithful := by rw [RightAction.toPerm_ofPerm]; exact x.faithful
  points := Finset.univ.toList
  full := by simp
  gens := x.gens
  generated := x.generated
  action := x.linear
  coords := x.coords
  bounded := x.bounded

def blank : x.frame.G →* Perm 0 := 1

def input := Affine.packet x.blank (Affine.Principal.zeroJob x.frame)

theorem short {s : ℕ} (hs : 2 ≤ s) (hp : x.p+1 ≤ s)
    (hw : x.frame.width+1 ≤ s) (hg : x.gens.length ≤ s) :
    x.input.length ≤ s^16 :=
  Affine.packet_bound x.blank (Affine.Principal.zeroJob x.frame) hs hp (by omega) hw hg

end Action

end GI.LogSquared.ModuleTest
end
