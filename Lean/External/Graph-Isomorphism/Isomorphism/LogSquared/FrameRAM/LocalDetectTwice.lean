module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectSubgroup

@[expose] public section

/-! # Double normal closure and equality of represented subgroups -/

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
open DualAxis.Detect

theorem Paired.twice (d : Paired Γ f) (hg : Label Γ g) :
    Member Γ (a := a) (fun i => Detect.twice (g i)) := by
  have w := d.toRead.hull hg
  have s := (w.cut d).toRead
  exact w.inside d.toRead (s.hull (w.enter d.toRead (fun i => Detect.inner (g i)) hg))

namespace Member
variable (w : Member Γ S) (d : Read Γ a)
include w d

theorem full : Num Γ (fun i => bit (S i = ⊤)) := by
  let n := fun i => (a i).order
  apply (every (fun i => (a i).labels) d.order (fun i x => x ∈ S i)
    (w.test (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
      (fun z => (a z.1).labels.rows.get z.2) (numbered _))).congr
  exact fun _ => congrArg bit (propext (Subgroup.eq_top_iff' _).symm)

theorem eq {T : ∀ i, Subgroup (a i).G} (q : Member Γ T) :
    Num Γ (fun i => bit (S i = T i)) := by
  let n := fun i => (a i).order
  let l := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hx := numbered (Γ := Γ) (fun i => (a i).labels)
  have p := w.test inc l hx
  have t := q.test inc l hx
  apply (every (fun i => (a i).labels) d.order (fun i x => x ∈ S i ↔ x ∈ T i)
    ((bit_and (implies p t) (implies t p)).congr fun _ => congrArg bit (propext iff_iff_implies_and_implies.symm))).congr
  exact fun _ => congrArg bit (propext ⟨Subgroup.ext,fun e x => by rw [e]⟩)
end Member
end Local

end Node

end GI.LogSquared.FrameRAM
end
