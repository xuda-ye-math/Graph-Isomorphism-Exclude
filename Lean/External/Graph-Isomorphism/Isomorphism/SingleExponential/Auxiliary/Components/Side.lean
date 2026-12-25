module

public import GITheory.Auxiliary.SingleExponential.Components.Side
public import Isomorphism.SingleExponential.Auxiliary.Basis.Maps

@[expose] public section

/-!
# A displayed strict restriction on one side

Keep the parent's ordered generators and ambient algebra coordinates.
Only the coefficient basis and generator lifts on the restricted
side change. The target shift is returned in ambient coordinates.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open Formula GI.Position.Batches GI.Auxiliary.Residue
open GI.Auxiliary.SingleExponential.Components BasisRAM

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G W : α → Type} [∀ i, Group (G i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {P : ∀ i, Family (ZMod (p i)) (G i) (W i)}
    {s t : ∀ i, G i → (W i)ˣ → Prop}

structure Shrunk (Γ : Context α) (b : ∀ i, IndexedBasis (ZMod (p i)) (W i))
    (l : ∀ i, List (G i)) (d : ∀ i, Side (P i) (s i) (t i))
    (a : ∀ i, IndexedBasis (ZMod (p i)) (d i).next.coeff) : Prop where
  basis : BasisRAM.Map Γ (fun i => (a i).2) (fun i => (b i).2)
    (fun i => (d i).next.coeff.val.toLinearMap)
  shift : Word Γ (fun i => vector (b i).2 (d i).shift.val)
  lifts : Word Γ (fun i => matrix (b i).2 ((l i).map fun g => ((d i).next.lift g).val))

namespace Shrunk

variable {b : ∀ i, IndexedBasis (ZMod (p i)) (W i)} {l : ∀ i, List (G i)}
    {d : ∀ i, Side (P i) (s i) (t i)}
    {a : ∀ i, IndexedBasis (ZMod (p i)) (d i).next.coeff}
    (h : Shrunk Γ b l d a)

include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Shrunk Δ (fun i => b (e i)) (fun i => l (e i)) (fun i => d (e i)) (fun i => a (e i)) :=
  ⟨h.basis.weaken f,h.shift.weaken f,h.lifts.weaken f⟩

theorem reindex (e : β → α) :
    Shrunk (Γ.reindex e) (fun i => b (e i)) (fun i => l (e i))
      (fun i => d (e i)) (fun i => a (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

end Shrunk

end GI.RAM.Auxiliary.SingleExponential.Components
