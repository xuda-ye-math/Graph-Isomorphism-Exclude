module

public import Isomorphism.LogSquared.FrameRAM.PacketPlayback

@[expose] public section

/-! # Polynomial storage independent of scalar field cardinalities -/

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
open GI.RAM.Auxiliary.SingleExponential GI.Position.Batches
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic.Aligned.Common
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Packet
open BasisRAM
variable (v : Node)

theorem seeds : v.seeds.length ≤ v.degree^2 := by
  have t := card_le_degree_pow (RightAction.ofPerm v.act)
    (by rw [RightAction.toPerm_ofPerm]; exact v.faithful)
  rw [Nat.card_fin,← pow_two] at t
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (v.v.q.seeds.short.trans t)

theorem scalar (hf : Function.Injective v.coeffMap) :
    v.B.m * v.B.e ≤ v.v.d^2 := by
  let _ := Module.Finite.of_basis (rowEndBasis v.native)
  have h := LinearMap.finrank_le_finrank_of_injective (f := v.coeffMap.toLinearMap) hf
  rw [finrank_eq_card_basis v.scalarBasis,finrank_eq_card_basis (rowEndBasis v.native),
    Fintype.card_fin,Fintype.card_fin,mul_comm v.B.n,v.dimension,← pow_two] at h
  exact h

theorem extension : 0 < v.B.e := (scalars v).positive

theorem width : v.tape.tests.length = v.v.d := by
  rw [tape,Coordinates.fromBasis,List.length_map,List.length_finRange,mul_comm,v.dimension]

theorem rows : v.tape.gens.length = v.v.d := by
  rw [tape,Coordinates.fromBasis,List.length_map,List.length_finRange,mul_comm,v.dimension]

structure Fits (N : ℕ) (v : Node) : Prop where
  floor : 2 ≤ N
  labels : v.degree + 1 ≤ N
  prime : v.p ≤ N
  height : v.v.d ≤ N
  coeff : v.B.m ≤ N^2

theorem Fits.lower {N : ℕ} {v : Node} (h : Fits N v) (b : Node)
    (prime : b.p = v.p) (deg : b.degree = v.degree) (hd : b.v.d ≤ v.v.d)
    (hf : Function.Injective b.coeffMap) : Fits N b := by
  refine ⟨h.floor,deg.symm ▸ h.labels,prime.symm ▸ h.prime,hd.trans h.height,?_⟩
  exact (Nat.le_mul_of_pos_right _ (extension b)).trans
    ((scalar b hf).trans (Nat.pow_le_pow_left (hd.trans h.height) 2))
end Packet

end Node

end GI.LogSquared.FrameRAM
end
