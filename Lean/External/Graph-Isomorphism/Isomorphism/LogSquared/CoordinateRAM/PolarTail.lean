module

public import Isomorphism.LogSquared.CoordinateRAM.PolarBatch
public import GIReduce.LogSquared.Coordinates.PlaneTable

@[expose] public section

/-! # Filter the orthogonal complement using two ambient polar evaluations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace PolarPlay

open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Orthogonal QuadraticMap Module

variable {B : α → Format} {m : α → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (B i).K}
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (B i).K (W i)]
    {Q : ∀ i, QuadraticForm (B i).K (W i)}
    {E : ∀ i, W i →ₗ[(B i).K] (Fin (m i) → (B i).K)}
    {v w : ∀ i, W i} {P : ∀ i, Plane (Q i)}

variable (s : Ground Γ B m A Q E) (t : ∀ i, CoverTable (W i))
    (ht : Archive.Visible Γ (fun i z => packRow (B i).pack (E i z)) (fun i => (t i).rows))

include s

theorem tailGround (P : ∀ i, Plane (Q i)) :
    Ground Γ B m A (fun i => (P i).tail) (fun i => (E i).comp (P i).rest.subtype) :=
  ⟨s.space,s.grid,fun i v => s.value i v.val⟩

include ht in
theorem tailTable (h : PlaneRows Γ B m E P) :
    Archive.Visible Γ (fun i (z : (P i).rest) => packRow (B i).pack (E i z.val))
      (fun i => (PlaneScan.residual (P i) (t i)).rows) := by
  let n := fun i => (t i).rows.length
  have u : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have x : Line (Γ.bindFin n) (fun z => B z.1) (fun z => m z.1)
      (fun z => E z.1 ((t z.1).rows.get z.2)) := ht.entries
  have d := s.pull u
  have f := d.space.field
  have y := h.pull u
  have k := bit_and ((d.pair y.left x).eq f.null f) ((d.pair y.right x).eq f.null f)
  have l := ht.filter (fun i => PlaneScan.inside (P i)) (k.congr fun z => by
    simp only [PlaneScan.inside,decide_eq_true_eq])
  apply Archive.Records.congr l
  intro i
  dsimp only [PlaneScan.residual]
  rw [← PlaneScan.tail_map,List.map_map]
  rfl

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
