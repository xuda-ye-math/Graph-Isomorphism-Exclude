module

public import Isomorphism.LogSquared.CoordinateRAM.SumForms
public import Isomorphism.LogSquared.CoordinateRAM.PolarLoop
public import GIReduce.LogSquared.Coordinates.PolarSums

@[expose] public section

/-! # Compose, subtract and sum indexed actions on the current covector -/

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

variable {m : α → ℕ}
    {A : ∀ i, Fin (m i) → Dual (K i) (V i) → Dual (K i) (V i)}
    {f g : ∀ i, Dual (K i) (V i) → Dual (K i) (V i)}

def IndexedOps (Γ : Context α) (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (A : ∀ i, Fin (m i) → Dual (K i) (V i) → Dual (K i) (V i)) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ j : ∀ z, Fin (m (e z)), Num Δ (fun z => (j z).val) →
      Operates Δ (fun z => c (e z)) (fun z => b (e z)) (fun z => A (e z) (j z))

theorem Operates.after (u : Operates Γ c b f) (v : Operates Γ c b g) :
    Operates Γ c b (fun i y => f i (g i y)) := by
  intro β Δ e w y hy γ Θ l t j hj
  exact u e w (fun z => g (e z) (y z)) (v e w y (@hy)) l t j hj

theorem IndexedOps.difference (u : IndexedOps Γ c b A) (hc : Nonunit.Visible Γ c) :
    IndexedOps Γ c b (fun i j y => y - A i j y) := by
  intro β Δ e w j hj γ Θ l t y hy δ Ξ d o r hr
  exact Entries.sub (c := fun z => c (e (l z))) (b := fun z => b (e (l z)))
    (x := y) (y := fun z => A (e (l z)) (j (l z)) (y z)) (@hy)
    (u e w j hj l t y (@hy)) (hc.weaken (chain w t)) d o r hr

theorem IndexedOps.total (u : IndexedOps Γ c b A) (hc : Nonunit.Visible Γ c)
    (hm : Num Γ m) : Operates Γ c b (fun i y => ∑ j, A i j y) := by
  intro β Δ e w y hy γ Θ l t j hj
  refine sumForms (b := fun z => b (e z)) (hc.weaken w) (hm.weaken w)
    (fun z r => A (e z) r (y z)) ?_ l t j hj
  intro δ Ξ d o r hr η Φ a v k hk
  exact u _ (chain w o) r hr (Δ := Ξ) id ⟨id,fun _ _ => rfl⟩
    (fun z => y (d z)) (hy.weaken o) a v k hk

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
