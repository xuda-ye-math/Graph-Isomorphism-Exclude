module

public import Isomorphism.LogSquared.FrameRAM.LocalFlat

@[expose] public section

/-! # Readable inclusion, top, bottom and disjointness -/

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

namespace Known
variable (d : Read Γ a)

theorem test (u : Known Γ U) (hx : Column Γ x) :
    Num Γ (fun i => bit (x i ∈ U i)) :=
  u.mem (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ x hx

theorem lift (u : Known Γ U) (n : α → ℕ) :
    Known (Γ.bindFin n) (a := fun z => a z.1) (fun z => U z.1) :=
  u.pull (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

include d
theorem bot : Known Γ (a := a) (fun _ => ⊥) := by
  constructor
  intro β Δ e inc y hy
  exact Read.equal (a := a ∘ e) (x := y) (y := fun _ => 0) hy (d.pull inc).zero

omit d in
theorem top : Known Γ (a := a) (fun _ => ⊤) := by
  constructor
  intro β Δ e inc y hy
  exact (Num.const Δ 1).congr (fun i => (bit_eq _ |>.mpr (Submodule.mem_top)).symm)

theorem le (u : Known Γ U) (v : Known Γ D) :
    Num Γ (fun i => bit (U i ≤ D i)) := by
  let n := fun i => (a i).degree
  have k : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact every (fun i => (a i).vectors) d.degree (fun i x => x ∈ U i → x ∈ D i)
    (implies (u.mem k _ (numbered _)) (v.mem k _ (numbered _)))

theorem zero (u : Known Γ U) : Num Γ (fun i => bit (U i = ⊥)) :=
  (le d u (bot d)).congr fun _ => congrArg bit (propext le_bot_iff)

theorem full (u : Known Γ U) : Num Γ (fun i => bit (U i = ⊤)) :=
  (le d (top (a := a)) u).congr fun _ => congrArg bit (propext top_le_iff)

omit d in
theorem inf (u : Known Γ U) (v : Known Γ D) : Known Γ (a := a) (fun i => U i ⊓ D i) := by
  constructor
  intro β Δ e inc y hy
  exact bit_and (u.mem inc y hy) (v.mem inc y hy)

theorem disjoint (u : Known Γ U) (v : Known Γ D) :
    Num Γ (fun i => bit (Disjoint (U i) (D i))) :=
  (zero d (inf u v)).congr fun _ => congrArg bit (propext disjoint_iff.symm)
end Known
end Local

end Node

end GI.LogSquared.FrameRAM
end
