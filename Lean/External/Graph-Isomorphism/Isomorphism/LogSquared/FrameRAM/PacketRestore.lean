module

public import Isomorphism.LogSquared.FrameRAM.PacketSave

@[expose] public section

/-! # Reconstruct the canonical section and read the coefficient operators -/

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
open GI.RAM.Auxiliary.SingleExponential.Double
variable {a : α → Node}

namespace Read
variable (h : Read Γ a) (p : Num Γ (fun i => (a i).p))
    (m : Num Γ (fun i => (a i).degree)) (z : ∀ i, 0 < (a i).B.n)
include h p

omit p in
theorem coeffWidth : Num Γ (fun i => (a i).B.m) :=
  series_count (f := fun i => basisAction (a i)) h.coeffs

theorem scalars : Nonunit.Visible Γ (fun i => (a i).B.field) :=
  Nonunit.of_table _ p h.extension h.field

theorem ring : Nonunit.Visible Γ (fun i => (a i).scalarBasis) :=
  Nonunit.of_table _ p (h.coeffWidth.mul h.extension) h.algebra

theorem basis : BasisRAM.Shown Γ (fun i => (a i).native) :=
  ⟨p,h.native.mul h.extension⟩

theorem coefficient (j : ∀ i, Fin (a i).B.m) (hj : Num Γ (fun i => (j i).val))
    (x : ∀ i, (a i).V) (hx : Word Γ (fun i => (a i).put (x i))) :
    Word Γ (fun i => (a i).put ((a i).coefficient (j i) (x i))) := by
  have b := h.basis p
  have t : BasisRAM.Map Γ (fun i => (a i).native) (fun i => (a i).native)
      (fun i => ((a i).coeffMap ((a i).B.coeff (j i))).unop) :=
    ⟨b,b,series_get (f := fun i => basisAction (a i)) h.coeffs j hj⟩
  exact t.apply x hx

include m z in
theorem ready : Lifts.Input.Ready Γ (fun i => model (a i) (z i)) := by
  refine Lifts.Input.ready ⟨h.scalars p,h.native⟩ m (fun i => (a i).seeds)
    (fun i => (a i).seed_top) ?_ (fun i j => rowUnit ((a i).operator ((a i).seeds.get j))) ?_ ?_
  · exact Word.congr h.seeds fun i => congrArg (Codec.permutation _).list.put
      (congrArg (fun f : (a i).H →* Perm (a i).degree => (a i).seeds.map f)
        (Lifts.view_act (a i).act (a i).faithful).symm)
  · exact fun i j => ⟨1,fun x => (one_smul (a i).F ((a i).operator ((a i).seeds.get j) x)).symm⟩
  apply (series_entries (f := fun i => lift (a i)) h.lifts).congr
  intro t
  exact columns_eq (a t.1).native (a t.1).native
    ((a t.1).operator ((a t.1).seeds.get t.2))
end Read
end Packet

end Node

end GI.LogSquared.FrameRAM
end
