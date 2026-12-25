module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFramePivot

@[expose] public section

/-! # Recover forward and inverse frame entries from conjugated units -/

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

def Entries (Γ : Formula.Context α) (d : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ r : ∀ z, Fin (m (u z)), Num Δ (fun z => (r z).val) →
    ∀ s : ∀ z, Fin (n (u z)), Num Δ (fun z => (s z).val) →
    TensorPlay.Scalar Δ (fun z => d (u z)) (fun z =>
      (c (u z)).repr (e (u z) (b (u z) (s z))) (r z))

theorem tables (h : Nonunit.Visible Γ d) (hm : Num Γ m)
    (t : Conjugation b c e Γ d) (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    let E := fun i => normalized (b i) (c i) (e i) (j i)
    Entries b c E Γ d ∧ Entries c b (fun i => (E i).symm) Γ d := by
  obtain ⟨hr,hs⟩ := pivot b c e h hm t j hj
  constructor
  · intro β Δ u inc r hrow s hcol
    exact Word.congr (t inc s _ hcol (hj.weaken inc) r _ hrow (hs.weaken inc)) fun z =>
      congrArg (row (Coordinates.fromBasis (d (u z))).tests)
        (forward_entry (b (u z)) (c (u z)) (e (u z)) (j (u z)) (s z) (r z)).symm
  intro β Δ u inc r hrow s hcol
  have x := t inc _ r (hj.weaken inc) hrow _ s (hr.weaken inc) hcol
  have y := t inc _ _ (hj.weaken inc) (hj.weaken inc) _ _ (hr.weaken inc) (hs.weaken inc)
  have ht := h.weaken inc
  apply Word.congr (ht.mul _ _ x (ht.inverse _ y))
  intro z
  apply congrArg (row (Coordinates.fromBasis (d (u z))).tests)
  exact (div_eq_mul_inv _ _).symm.trans
    (backward_entry (b (u z)) (c (u z)) (e (u z)) (j (u z)) (r z) (s z)).symm

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
