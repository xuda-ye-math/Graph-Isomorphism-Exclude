module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameTables
public import Isomorphism.LogSquared.CoordinateRAM.PointActionExpansion

@[expose] public section

/-! # Multiply rectangular matrices in different source and target bases -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.FrameScale
open GI.RAM.First.Quartic.Inflation.Affine
namespace FramePlay
open scoped _root_.Classical
variable {p k n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V W : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (K i) (W i)]
    {d : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (c : ∀ i, Basis (Fin (m i)) (K i) (W i))
    (e : ∀ i, V i ≃ₗ[K i] W i)


variable {l : α → ℕ} {U : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (K i) (U i)]
    (w : ∀ i, Basis (Fin (l i)) (K i) (U i)) (f : ∀ i, W i ≃ₗ[K i] U i)

theorem through (i : α) (x : V i) (r : Fin (l i)) :
    (∑ j, (c i).repr (e i x) j * (w i).repr (f i (c i j)) r) =
      (w i).repr ((e i).trans (f i) x) r := by
  have t := congrArg (fun v => (w i).coord r (f i v)) ((c i).sum_repr (e i x))
  simpa only [map_sum,map_smul,Basis.coord_apply,
    smul_eq_mul,LinearEquiv.trans_apply] using t

theorem compose (h : Nonunit.Visible Γ d) (hm : Num Γ m)
    (he : Entries b c e Γ d) (hf : Entries c w f Γ d) :
    Entries b w (fun i => (e i).trans (f i)) Γ d := by
  intro β Δ u inc r hr s hs
  let term := fun i j => (c (u i)).repr (e (u i) (b (u i) (s i))) j *
    (w (u i)).repr (f (u i) (c (u i) j)) (r i)
  refine Word.congr (f := fun i => row (Coordinates.fromBasis (d (u i))).tests
    (∑ j, term i j)) ?_ (fun i => congrArg (row (Coordinates.fromBasis (d (u i))).tests)
      (through c e w f (u i) (b (u i) (s i)) (r i)))
  apply TensorEntry.fieldSum (h.weaken inc) (hm.weaken inc) term
  intro γ Θ t it j hj
  have v : Inclusion Γ Θ (u ∘ t) := ⟨it.port ∘ inc.port,fun i x =>
    (it.value (inc.port i) x).trans (inc.value i (t x))⟩
  exact (h.weaken v).mul _ _ (he v j hj (fun i => s (t i)) (hs.weaken it))
    (hf v (fun i => r (t i)) (hr.weaken it) j hj)

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
