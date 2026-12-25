module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Conjugacy
public import GIReduce.Algebra.Finite.UnitLift

@[expose] public section

/-!
# Stable-range correction in a displayed prime algebra

Use complementary idempotents modulo the radical, starting with
the prescribed element and an inner inverse. Lift the resulting
adjustment, and form the corrected unit in the original algebra.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open UnitRAM GI.RAM.Quartic.Aligned.Common

section

variable {α : Type} {Γ : Formula.Context α} {s : α → UnitRAM.Stage}
    (h : UnitRAM.Ready Γ s) (one : Word Γ (fun i => (s i).row 1))
    (x : ∀ i, (s i).B) (hx : Word Γ (fun i => (s i).row (x i)))
include h one hx

theorem regularPair :
    Word Γ (fun i => (s i).pack (Cut.regularPair (s i).c (x i))) := by
  let y := fun i => Cut.inversePiece 1 1 (x i) (Cut.inner (s i).c (x i))
  let z := fun i k => Cut.loop (s i).c 1 1 k (x i) (y i)
  let v := fun i k => (s i).pack (z i k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun t => v t.1 t.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have hy := h.piece (fun _ => 1) (fun _ => 1) x one one hx
  have init : Word Γ (fun i => v i 0) := (Fields.frame_word hx).append hy
  have cur : Word Δ (fun t => v t.1 t.2) := Word.input Δ none
  have step := (h.weaken inc).move (fun _ => 1) (fun _ => 1)
    (fun t => z t.1 t.2) (one.weaken inc) (one.weaken inc) cur
  exact Word.iterate (v := v) init h.count
    (step.congr (fun t => congrArg (s t.1).pack
      ((s t.1).advance 1 1 t.2 (x t.1) (y t.1)).symm))
    h.capacity (fun i k _ => (s i).small (z i k))

theorem regular :
    Word Γ (fun i => (s i).row (regularAdjustment (s i).c (x i))) := by
  obtain ⟨ha,hb⟩ := Fields.split (regularPair h one x hx)
  let z := fun i => Cut.regularPair (s i).c (x i)
  have prod := h.mul x (fun i => (z i).2) hx hb
  exact h.mul _ (fun i => (z i).1) (h.sub (fun _ => 1) _ one prod) ha

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)
include h

theorem adjust (x : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => vector (b i)
      (GI.FiniteAlgebra.adjust (Double.Base.prime (p i)) (b i) (x i))) := by
  let r := fun i => UnitRAM.reduction (b i)
  have z := UnitRAM.stage_ready h
  have hr := UnitRAM.radical_basis h
  have q := z.quotient r hr
  have one := (z.project r hr (fun _ => 1) h.one).congr
    (fun i => congrArg (r i).quotient.row (map_one (r i).project))
  have a := regular q one (fun i => (r i).project (x i)) (z.project r hr x hx)
  exact a.congr fun i => (r i).row_repr _

theorem correct (x y : ∀ i, A i)
    (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i))) :
    Word Γ (fun i => vector (b i)
      (correctUnit (Double.Base.prime (p i)) (b i) (x i) (y i)).val) := by
  have d := UnitRAM.stage_ready h
  have a := d.sub (fun _ => 1) _ h.one (h.mul x y hx hy)
  exact d.add x _ hx (d.mul _ _ a (adjust h x hx))

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
