module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring
public import GIReduce.Auxiliary.SingleExponential.Rectangle.Images

@[expose] public section

/-!
# One-sided actions in the coordinates of an invariant subspace

An inclusion is used for both writing and reading the ambient vector.
Only the coefficient and the images of the basis vectors are needed.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {m : α → ℕ} {W : α → Type} [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (W i)}

namespace Map

variable {f : ∀ i, V i →ₗ[ZMod (p i)] W i} (h : Map Γ b c f)
    (hi : ∀ i, Function.Injective (f i))
    (T : ∀ i, RowEnd (ZMod (p i)) (V i))

include h hi

theorem pack (hT : Word (Γ.bindFin n) (fun z =>
    vector (c z.1) (f z.1 ((T z.1).unop (b z.1 z.2))))) :
    Word Γ (fun i => vector (rowEndBasis (b i)) (T i)) :=
  h.source.pack T (h.source.collect b (fun i => (T i).unop)
    ((h.liftFin n).back (fun z => hi z.1) _ hT))

variable (s : Nonunit.Visible Γ c)
    (x : ∀ i, W i) (hx : Word Γ (fun i => vector (c i) (x i)))

include s hx

theorem mulRight (e : ∀ i v, f i ((T i).unop v) = f i v * x i) :
    Word Γ (fun i => vector (rowEndBasis (b i)) (T i)) := by
  apply h.pack hi
  have hb := (h.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)
  exact ((s.liftFin n).mul (fun z => f z.1 (b z.1 z.2)) (fun z => x z.1)
    hb (hx.liftFin n)).congr fun z => congrArg (vector (c z.1)) (e z.1 (b z.1 z.2)).symm

theorem mulLeft (e : ∀ i v, f i ((T i).unop v) = x i * f i v) :
    Word Γ (fun i => vector (rowEndBasis (b i)) (T i)) := by
  apply h.pack hi
  have hb := (h.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)
  exact ((s.liftFin n).mul (fun z => x z.1) (fun z => f z.1 (b z.1 z.2))
    (hx.liftFin n) hb).congr fun z => congrArg (vector (c z.1)) (e z.1 (b z.1 z.2)).symm

end Map

open GI.Auxiliary.SingleExponential.Rectangle

theorem range (π : ∀ i, W i →ₐ[ZMod (p i)] RowEnd (ZMod (p i)) (V i))
    (h : Map Γ c (fun i => rowEndBasis (b i)) (fun i => (π i).toLinearMap)) :
    Map Γ (fun i => (rangeBasis (π i) (c i) (b i)).2) (fun i => rowEndBasis (b i))
      (fun i => (π i).range.val.toLinearMap) :=
  h.target.embedded (fun i => (π i).range.toSubmodule) (fun i => imageRows (π i) (c i))
    (fun i => image_span (π i) (c i)) h.images

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
