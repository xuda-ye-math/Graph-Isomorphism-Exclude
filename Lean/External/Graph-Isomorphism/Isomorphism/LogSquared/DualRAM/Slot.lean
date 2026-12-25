module

public import Isomorphism.LogSquared.DualRAM.Inverse
public import Isomorphism.LogSquared.CircuitRAM.Membership
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Equations
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Width

@[expose] public section

/-! # The ordered letter generators and their independently scaled dual lifts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

open GI.Vector.Coordinates.Alternating
open Module

/-- Dual lifts need not multiply without scalars. Their projections have
to generate the natural alternating group. The primes dividing the group
order are allowed. -/
structure SlotInput where
  p : ℕ
  [prime : Fact p.Prime]
  F : Type
  [field : Field F]
  [algebra : Algebra (ZMod p) F]
  [finite : Finite F]
  V : Type
  [add : AddCommGroup V]
  [space : Module F V]
  [finiteV : Finite V]
  [pos : Nontrivial V]
  j : ℕ
  seven : 7 ≤ j
  ρ : ProjectiveRight F (alternatingGroup (Fin j)) V
  simple : ∀ U : Submodule F V, (∀ g, ∀ v ∈ U, ρ.act g v ∈ U) → U = ⊥ ∨ U = ⊤
  c : Coordinates (ZMod p) (Dual F V)
  gens : List (lifts ρ)
  generated : listGroup (gens.map (dualLift ρ).q) = ⊤

attribute [instance] SlotInput.prime SlotInput.field SlotInput.algebra SlotInput.finite
  SlotInput.add SlotInput.space SlotInput.finiteV SlotInput.pos

namespace SlotInput

variable (z : SlotInput)

abbrev A := alternatingGroup (Fin z.j)

def slot : Slot z.F z.V where
  Ω := Fin z.j
  large := by rw [Nat.card_fin]; exact (by decide : 6 ≤ 7).trans z.seven
  dim := inferInstance
  nontrivial := z.pos
  ρ := z.ρ
  simple := z.simple

abbrev dim := finrank z.F z.V

def board : Display where
  p := z.p
  F := z.F
  V := Dual z.F z.V
  finite := Finite.of_injective (fun l : Dual z.F z.V => ⇑l) (fun _ _ h => LinearMap.ext (congrFun h))
  c := z.c

abbrev L := dualLift z.ρ

def labels : List (Perm z.j) := (z.gens.map z.L.q).map z.A.subtype

def matrices : List z.board.group := z.gens.map z.L.f

theorem same_size : z.matrices.length = z.labels.length := by
  change (z.gens.map z.L.f).length = _
  simp only [labels,List.length_map]

theorem covers : listGroup z.labels = z.A := by
  rw [labels,listGroup_map]
  change Subgroup.map z.A.subtype (listGroup (z.gens.map (dualLift z.ρ).q)) = _
  rw [z.generated,Subgroup.map_top,Subgroup.range_subtype]

def script (g : z.A) := circuit z.labels (z.A.subtype g)

def lift (g : z.A) := Evaluate.output z.gens (z.script g)

theorem correct (g : z.A) : z.L.q (z.lift g) = g := by
  obtain ⟨_,t,ht⟩ := computed z.labels (z.A.subtype g)
  have h : z.A.subtype g ∈ listGroup z.labels := by
    rw [z.covers]; exact g.property
  rw [target,ite_eq_left h] at ht
  apply Subtype.val_injective
  change z.A.subtype (z.L.q (z.lift g)) = z.A.subtype g
  rw [lift,← Evaluate.output_map,← Evaluate.output_map]
  change Evaluate.output z.labels (z.script g) = _
  rw [Evaluate.output,script,ht,List.getLastD_concat]

theorem legal (g : z.A) : LegalProgram z.matrices.length (z.script g) := by
  rw [z.same_size]
  exact (computed _ _).1

def image (g : z.A) : z.board.group := z.L.f (z.lift g)

theorem evaluated (g : z.A) : Evaluate.output z.matrices (z.script g) = z.image g :=
  Evaluate.output_map z.gens _ z.L.f

end SlotInput

end GI.LogSquared.ShortDual
end
