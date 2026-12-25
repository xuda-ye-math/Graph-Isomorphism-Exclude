module

public import Isomorphism.LogSquared.CoordinateRAM.VectorScan

@[expose] public section

/-! # Sum covectors coordinatewise in the representation field -/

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

theorem Entries.sub {y : ∀ i, Dual (K i) (V i)}
    (hx : Entries Γ c b x) (hy : Entries Γ c b y) (hc : Nonunit.Visible Γ c) :
    Entries Γ c b (fun i => x i - y i) := by
  intro β Δ e u j hj
  exact sub_row (ds := fun z => (Coordinates.fromBasis (c (e z))).tests)
    (x := fun z => x (e z) (b (e z) (j z))) (y := fun z => y (e z) (b (e z) (j z)))
    (hc.prime.weaken u) (hx e u j hj) (hy e u j hj)

theorem sumForms (hc : Nonunit.Visible Γ c) {m : α → ℕ} (hm : Num Γ m)
    (f : ∀ i, Fin (m i) → Dual (K i) (V i))
    (w : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ r : ∀ z, Fin (m (e z)), Num Δ (fun z => (r z).val) →
        Entries Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => f (e z) (r z))) :
    Entries Γ c b (fun i => ∑ r, f i r) := by
  intro β Δ e u j hj
  let l := fun z => m (e z)
  have v : Inclusion Δ (Δ.bindFin l) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Word.congr (Factor.field_sum (hc.weaken u) (hm.weaken u)
    (fun z r => f (e z) r (b (e z) (j z)))
    (w _ (chain u v) Sigma.snd (Num.finIndex Δ l)
      (Δ := Δ.bindFin l) id ⟨id,fun _ _ => rfl⟩ (fun z => j z.1) (hj.liftFin l)))
  intro z
  simp only [LinearMap.sum_apply]

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
