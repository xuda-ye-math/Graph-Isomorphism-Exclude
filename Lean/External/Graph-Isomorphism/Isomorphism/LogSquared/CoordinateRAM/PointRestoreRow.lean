module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreOrthogonal

@[expose] public section

/-! # Compute the row stabilizer by two compressed scans -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.FiniteAlgebra.Transport GI.LogSquared.Positions
variable {G P : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] {n : α → ℕ}
    (D : ∀ i, GI.Service.Domain (G i) (P i)) (u : ∀ i, G i →* Perm (n i))
    (hu : ∀ i, Function.Injective (u i)) (hn : Num Γ n)
    (hp : Num Γ (fun i => Fintype.card (P i)))


variable {I : α → Type} (A : ∀ i, Named (G i) (I i))
    (B : ∀ i, (A i).Catalogue)
    (v : ∀ i, (A i).Vectors → Bits) (f : ∀ i, (A i).Forms → Bits)
    (x : ∀ i, (A i).Frame)

variable [∀ i j, Fintype ((A i).V j)] [∀ i j, DecidableEq ((A i).V j)]
    [∀ i j, Fintype ((A i).covectors j)] [∀ i j, DecidableEq ((A i).covectors j)]
open GI.FiniteAlgebra

def VectorReads (Γ : Formula.Context α) : Prop :=
  ReadsMarks u v (fun i y => ((A i).action y.1).vectors) (fun _ y => y.2) Γ

def FormReads (Γ : Formula.Context α) : Prop :=
  ReadsMarks u f (fun i y => (Movement.dual ((A i).action y.1)).vectors)
    (fun _ y => y.2) Γ

include hu hn hp in
theorem rowScan (base : ∀ i, List (G i))
    (hb : PermList Γ (fun i => (base i).map (u i))) (frame : ShownFrame A v f x Γ)
    (vec : VectorReads u A v Γ) (form : FormReads u A f Γ) :
    PermList Γ (fun i => ((A i).rowList (D i) (x i) (base i)).map (u i)) := by
  have hv := runMarks D u hu hn hp v
    (fun i y => ((A i).action y.1).vectors) (fun _ y => y.2)
    (fun i => (x i).1) base hb frame.1 vec
  exact runMarks D u hu hn hp f
    (fun i y => (Movement.dual ((A i).action y.1)).vectors) (fun _ y => y.2)
    (fun i => (x i).2) (fun i => Tests.loop (D i) (A i).vectorStep (x i).1 (base i))
    hv frame.2 form

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
