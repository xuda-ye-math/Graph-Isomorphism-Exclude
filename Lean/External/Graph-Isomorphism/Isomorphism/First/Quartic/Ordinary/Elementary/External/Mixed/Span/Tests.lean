module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Embedding

@[expose] public section

/-!
# The raw two-copy test on a moved source and a target
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)


open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.Position.Batches GI.RAM.Quartic.Elimination

open GI.RAM.Quartic.Nonunit
open GI.FiniteAlgebra
open MulOpposite

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Prime.Job}

variable (h : Prime.Seen Γ x)

include h

theorem scalarAt (u : ∀ i, (x i).N.Cᵐᵒᵖ) (v : ∀ i, (x i).N.V)
    (hu : Word Γ (fun i => scalar (x i) (u i))) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row (u i • v i)) := by
  let _ : ∀ i, FiniteDimensional (ZMod (x i).B.p) (x i).N.V := fun i => Module.Finite.of_basis (x i).b
  exact multiply (fun i => (x i).r) (fun i => basis (x i)) (fun i => rep (x i))
    h.prime h.m (RestoreRAM.width h) (RestoreRAM.basis h) (representation h) u v hu hv

theorem exposed (hf : ∀ i, Faithful (x i)) : Nonunit.Visible Γ (fun i => basis (x i)) := by
  let _ : ∀ i, FiniteDimensional (ZMod (x i).B.p) (x i).N.V := fun i => Module.Finite.of_basis (x i).b
  exact algebra (fun i => (x i).r) (fun i => basis (x i)) (fun i => rep (x i))
    h.prime h.m (RestoreRAM.width h) (RestoreRAM.basis h) (representation h) hf

theorem inputs (hf : ∀ i, Faithful (x i)) (rs ts : ∀ i, List (x i).N.V)
    (hr : Word Γ (fun i => (x i).rows (rs i))) (ht : Word Γ (fun i => (x i).rows (ts i))) :
    UnitRAM.Input Γ (fun i => test (x i) (rs i) (ts i)) := by
  refine ⟨exposed h hf,h.n,hr,ht,?_⟩
  intro β Δ e k hk u v hu hv
  exact scalarAt (h.pull e k hk) u v hu hv

theorem raw (op : UnitRAM.Serves) (hf : ∀ i, Faithful (x i)) (rs ts : ∀ i, List (x i).N.V)
    (hr : Word Γ (fun i => (x i).rows (rs i))) (ht : Word Γ (fun i => (x i).rows (ts i)))
    (g : ∀ i, (x i).N.A.ambient) (hg : Scan.Table Γ (fun i => (x i).amb (g i))) :
    Word Γ (fun i => Elimination.result (coordinates (x i)).tests
      ((x i).N.D.rawCorrection (x i).B.e (x i).N.a (x i).b (rs i) (ts i) (g i))) :=
  op (inputs h hf _ ts (acted h g hg hr) ht)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

