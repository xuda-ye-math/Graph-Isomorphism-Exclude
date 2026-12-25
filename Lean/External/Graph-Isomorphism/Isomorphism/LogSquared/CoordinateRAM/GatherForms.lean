module

public import Isomorphism.LogSquared.CoordinateRAM.LastTest
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-! # Concatenate computed rows without indexing a product space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

theorem gatherForms {I : α → Type} (l : ∀ i, List (I i))
    (f : ∀ i, I i → List (Dual (K i) (V i))) (hn : Num Γ n)
    (hl : Num Γ (fun i => (l i).length))
    (w : FormList (Γ.bindFin (fun i => (l i).length)) (fun z => c z.1) (fun z => b z.1)
      (fun z => f z.1 ((l z.1).get z.2))) :
    FormList Γ c b (fun i => (l i).flatMap (f i)) := by
  apply unpack
  exact Archive.flatMap (f := fun i => formWord (c i) (b i)) l f hl
    (w.pack (hn.liftFin fun i => (l i).length))

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
