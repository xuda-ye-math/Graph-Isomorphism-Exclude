module

public import Isomorphism.LogSquared.FrameRAM.LocalPartSplit
public import GIReduce.LogSquared.Positions.TreeDualDetectSite

@[expose] public section

/-! # Membership in the preimage of the inner action -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open Submodule
variable [∀ i, (S i).Normal]
namespace Member
variable (m : Member Γ S) (d : Paired Γ f) (e : ∀ i, (a i).Splits (S i))
include m d e

theorem compare (hg : Label Γ g) (y : ∀ i, S i)
    (hy : Label Γ (a := fun i => (a i).cut (S i)) y) :
    Num Γ (fun i => bit (DualAxis.loud (a i).act (S i) (g i) =
      DualAxis.loud (a i).act (S i) (y i).val)) :=
  (m.loud d e).toRead.sameAction (a := fun i => (a i).movedAction (S i)) (g := g) (h := fun i => (y i).val) hg
    (m.forget d.toRead y hy)

theorem innerTest (hg : Label Γ g) :
    Num Γ (fun i => bit (g i ∈ innerPreimage (a i).act (S i))) := by
  let b := fun i => (a i).cut (S i)
  let n := fun i => (b i).order
  let l := fun z : Σ i, Fin (n i) => (b z.1).labels.rows.get z.2
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let _ : ∀ z : Σ i, Fin (n i), (S z.1).Normal := fun z => inferInstance
  have h := (m.pull inc).compare (d.lift n) (fun z : Σ i, Fin (n i) => e z.1)
    (g := fun z : Σ i, Fin (n i) => g z.1) (hg.liftFin n) l (numbered _)
  apply (anyRow (fun i => (b i).labels) (m.cut d).order
    (fun i y => DualAxis.loud (a i).act (S i) (g i) =
      DualAxis.loud (a i).act (S i) ((S i).subtype y)) h).congr
  intro i
  apply congrArg bit
  exact propext ⟨by rintro ⟨x,hx⟩; exact ⟨_,x.property,hx.symm⟩,by
    rintro ⟨x,hx,r⟩; exact ⟨⟨x,hx⟩,r.symm⟩⟩

theorem inner :
    Member Γ (a := a) (fun i => innerPreimage (a i).act (S i)) := by
  constructor
  intro β Δ t inc x hx
  let _ : ∀ i, (S (t i)).Normal := fun _ => inferInstance
  exact (m.pull inc).innerTest (d.pull inc) (fun i => e (t i)) (g := x) hx

end Member
end Local

end Node

end GI.LogSquared.FrameRAM
end
