module

public import Isomorphism.LogSquared.CoordinateRAM.PairedList

@[expose] public section

/-! # Index a returned form in the same order as its extra label -/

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

open GI.LogSquared.Classical.Twist.Data
variable [∀ i, FiniteDimensional (K i) (V i)]
variable {t : ∀ i, List (Fourth (K i) (Dual (K i) (V i)))}

theorem PairedList.length (ht : PairedList Γ c b t) : Num Γ (fun i => (t i).length) :=
  (FormList.count ht).congr fun _ => List.length_map _

theorem PairedList.entry (ht : PairedList Γ c b t)
    (r : ∀ i, Fin (t i).length) (hr : Num Γ (fun i => (r i).val)) :
    Entries Γ c (fun i => square (square (b i)))
      (fun i => pairing (K i) (V i) ((t i).get (r i))) := by
  intro β Δ e u j hj
  have g := FormList.grid ht e u (fun z => (r (e z)).cast (List.length_map _).symm) j
    (hr.weaken u) hj
  apply Word.congr g
  intro z
  simp

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
