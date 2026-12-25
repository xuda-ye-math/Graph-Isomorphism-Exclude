module

public import Isomorphism.LogSquared.CoordinateRAM.AxisSearch
public import GIMachine.Quartic.Affine.Spectral.Arithmetic
public import GIReduce.LogSquared.Coordinates.AxisSquare

@[expose] public section

/-! # Read a weighted sum of matrices in a common displayed order -/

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

variable {R : α → Type} {rs : ∀ i, List (R i)}
    (hc : Nonunit.Visible Γ c) (hm : Num Γ (fun i => (rs i).length)) (hn : Num Γ n)
private theorem eval_sum {S F : Type} [Field F] {n : ℕ} (w : Fin n → F)
    (A : Fin n → Matrix S S F) (r s : S) :
    (∑ j, w j * A j r s) = (∑ j, w j • A j) r s := by
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

include hc hm hn in
theorem tableSum (w : ∀ i, Fin (n i) → K i) (A : ∀ i, Fin (n i) → Matrix (R i) (R i) (K i))
    (hw : Scalar (Γ.bindFin n) (fun z => c z.1) (fun z => w z.1 z.2))
    (ha : Spectral.Table (Γ.bindFin n) (fun z => c z.1) (fun z => rs z.1)
      (fun z => A z.1 z.2)) :
    Spectral.Table Γ c rs (fun i => ∑ j, w i j • A i j) := by
  apply Spectral.Table.make (A := fun i => ∑ j, w i j • A i j) hc hm
  intro β Δ e u r s hr hs
  let l := fun z => n (e z)
  let f : (Σ z, Fin (l z)) → (Σ i, Fin (n i)) := fun z => ⟨e z.1,z.2⟩
  have v : Inclusion (Γ.bindFin n) (Δ.bindFin l) f := by
    refine ⟨Option.map u.port,?_⟩
    rintro (_|j) z
    · rfl
    · exact u.value j z.1
  have d := (hc.weaken u).liftFin l
  have ha' := Word.weaken ha v
  have a := Spectral.Table.entry (Γ := Δ.bindFin l)
    (p := fun z => p (e z.1)) (b := fun z => c (e z.1))
    (A := fun z => A (e z.1) z.2) (rs := fun z => rs (e z.1))
    (r := fun z => r z.1) (s := fun z => s z.1)
    ha' d ((hm.weaken u).liftFin l) (hr.liftFin l) (hs.liftFin l)
  unfold Scalar at hw
  have q := Word.weaken hw v
  have h := d.mul (fun z => w (e z.1) z.2) (fun z => A (e z.1) z.2 (r z.1) (s z.1))
    q a
  have result := Factor.field_sum (n := l) (hc.weaken u) (hn.weaken u)
    (fun z j => w (e z) j * A (e z) j (r z) (s z)) h
  apply Word.congr result
  intro z
  rw [eval_sum]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
