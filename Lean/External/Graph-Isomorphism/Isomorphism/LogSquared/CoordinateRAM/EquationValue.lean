module

public import Isomorphism.LogSquared.CoordinateRAM.SumForms
public import GIMachine.Quartic.Affine.Twisted.Power
public import GITheory.LogSquared.Classical.FixedTests

@[expose] public section

/-! # Evaluate a displayed linear constraint on an arbitrary covector -/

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

open GI.LogSquared.Classical.Twist.Data
variable {f : ∀ i, Dual (K i) (Dual (K i) (V i))}
    {y : ∀ i, Dual (K i) (V i)}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (hf : Entries Γ c (fun i => (b i).dualBasis) f)

theorem expandForm {R W : Type} [Field R] [AddCommGroup W] [Module R W] {r : ℕ}
    (b : Basis (Fin r) R W) (f : Dual R (Dual R W)) (x : Dual R W) :
    ∑ i, x (b i) * f (b.dualBasis i) = f x := by
  have h := congrArg f (b.dualBasis.sum_repr x)
  simpa only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_repr] using h

theorem Entries.scale {z : ∀ i, K i} (hx : Entries Γ c b x)
    (hz : Scalar Γ c z) (hc : Nonunit.Visible Γ c) :
    Entries Γ c b (fun i => z i • x i) := by
  intro β Δ e u j hj
  exact (hc.weaken u).mul (fun l => z (e l)) (fun l => x (e l) (b (e l) (j l)))
    (Word.weaken (w := fun i => row (Coordinates.fromBasis (c i)).tests (z i)) hz u) (hx e u j hj)

include hc hn hf
theorem evaluateForm (hx : Entries Γ c b x) :
    Scalar Γ c (fun i => f i (x i)) := by
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have v := (hc.liftFin n).mul _ _
    (hx _ inc Sigma.snd (Num.finIndex Γ n)) (hf _ inc Sigma.snd (Num.finIndex Γ n))
  apply (Factor.field_sum hc hn (fun i r => x i (b i r) * f i ((b i).dualBasis r)) v).congr
  intro i
  rw [expandForm]

theorem removeForm (hx : Entries Γ c b x) (hy : Entries Γ c b y) :
    Entries Γ c b (fun i => removeAt (f i) (x i) (y i)) := by
  have z := evaluateForm hc hn (@hf) (@hx)
  have w := evaluateForm hc hn (@hf) (@hy)
  let r := fun i => f i (y i) * (f i (x i))⁻¹
  have u : Scalar Γ c r := hc.mul (fun i => f i (y i)) (fun i => (f i (x i))⁻¹)
    w (hc.inverse (fun i => f i (x i)) z)
  have he : (fun i => removeAt (f i) (x i) (y i)) =
      (fun i => y i - (f i (y i) * (f i (x i))⁻¹) • x i) :=
    funext fun i => by rw [removeAt_eq,mul_smul]
  rw [he]
  intro β Δ e t j hj
  refine Entries.sub (x := y) (y := fun i => r i • x i) (b := b) (@hy) ?_ hc e t j hj
  intro γ Θ l v k hk
  exact Entries.scale (x := x) (z := r) (b := b) (@hx) u hc l v k hk

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
