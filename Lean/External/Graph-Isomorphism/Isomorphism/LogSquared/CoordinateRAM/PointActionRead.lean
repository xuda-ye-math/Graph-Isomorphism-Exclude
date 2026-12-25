module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionAddress

@[expose] public section

/-! # Supply all product entries from source addresses and one local matrix query -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

variable {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {W : ∀ i, X i → Type} [∀ i x, AddCommGroup (W i x)] [∀ i x, Module (K i) (W i x)]
    {w : ∀ i, X i → ℕ} (B : ∀ i x, Basis (Fin (w i x)) (K i) (W i x))
    {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] x, W i x))
    {l : ∀ i, List (X i)} (hl : ∀ i, Listing (l i))

variable {H : α → Type} [∀ i, Group (H i)]
    (M : ∀ i, TensorMotion (K i) (W i) (H i)) (g : ∀ i, H i)

def Sources (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ x : ∀ i, X (u i), Address (fun i => hl (u i)) Δ x →
      Address (fun i => hl (u i)) Δ (fun i => (M (u i)).π (g (u i)) (x i))

def Local (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ x : ∀ i, X (u i), Address (fun i => hl (u i)) Δ x →
    ∀ r : ∀ i, Fin (w (u i) (x i)), Num Δ (fun i => (r i).val) →
    ∀ s : ∀ i, Fin (w (u i) ((M (u i)).π (g (u i)) (x i))), Num Δ (fun i => (s i).val) →
    Word Δ (fun i => row (Coordinates.fromBasis (b (u i))).tests
      ((M (u i)).localMatrix (B (u i)) (g (u i)) (x i) (r i) (s i)))

variable [∀ i x, NeZero (w i x)]

include B d in
theorem factors (hm : Num Γ m) (hs : Num Γ (fun i => (l i).length))
    (hw : Radix.Entries (Γ := Γ) w l)
    (src : Sources hl M g Γ) (a : Local B hl M g Γ b) :
    Factors M B g (columnIndex (w := w) hl) Γ b l := by
  intro β Δ u inc r hr s ht
  let t := fun i => (l (u i)).length
  let e := fun z : Σ i, Fin (t i) => u z.1
  have j : Inclusion Γ (Δ.bindFin t) e := ⟨some ∘ inc.port,fun i z => inc.value i z.1⟩
  have h := getAddress (fun z => hl (e z)) Sigma.snd (Num.finIndex Δ t)
  have f : Radix.Entries (Γ := Δ.bindFin t) (fun z => w (e z)) (fun z => l (e z)) := by
    intro γ Θ v vj
    exact hw (e ∘ v) ⟨vj.port ∘ j.port,fun i z => (vj.value (j.port i) z).trans (j.value i (v z))⟩
  have read := namedDigit (fun z => B (e z)) (fun z => d (e z)) (fun z => hl (e z))
    (hm.weaken j) (hs.weaken j) f
  exact a j _ h _ (read (fun z => r z.1) (hr.liftFin t) _ h) _
    (read (fun z => s z.1) (ht.liftFin t) _ (src j _ h))

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
