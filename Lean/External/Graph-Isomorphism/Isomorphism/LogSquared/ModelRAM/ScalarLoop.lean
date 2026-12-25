module

public import Isomorphism.LogSquared.ModelRAM.Prepared
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-! # Uniform bounded iteration in a selected extension field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {u : α → Format} {x y : ∀ i, (u i).K}

variable {β : Type} {Δ : Formula.Context β} {e : β → α} {n : α → ℕ}

theorem Supply.weaken (s : Supply Γ u) (g : Inclusion Γ Δ e) :
    Supply Δ (fun i => u (e i)) :=
  ⟨s.prime.weaken g,s.degree.weaken g,s.count.weaken g⟩

theorem Scalar.weaken (h : Scalar Γ u x) (g : Inclusion Γ Δ e) :
    Scalar Δ (fun i => u (e i)) (fun i => x (e i)) := Word.weaken (Γ := Γ) (w := fun i => (u i).pack (x i)) h g

theorem Scalar.lift (h : Scalar Γ u x) (k : α → ℕ) :
    Scalar (Γ.bindFin k) (fun z => u z.1) (fun z => x z.1) := Word.liftFin h k

theorem Scalar.congr (h : Scalar Γ u x) (g : ∀ i, x i = y i) :
    Scalar Γ u y := funext g ▸ h

theorem Scalar.sub (h : Scalar Γ u x) (k : Scalar Γ u y) (s : Supply Γ u) :
    Scalar Γ u (fun i => x i - y i) :=
  (h.add (k.neg s) s).congr fun _ => (sub_eq_add_neg ..).symm

theorem Format.bound (b : Format) (v : b.K) :
    (b.pack v).length ≤ b.a + 1 + b.a * b.p := by
  have h := Coeff.vector_length (p := b.p) (List.finRange b.a) v
  simp only [List.length_finRange] at h
  exact h

theorem scalar_loop (s : Supply Γ u) (hn : Num Γ n) (v : ∀ i, ℕ → (u i).K)
    (init : Scalar Γ u (fun i => v i 0))
    (step : ∀ {Δ : Formula.Context (Σ i, Fin (n i))},
      Inclusion (Γ.bindFin n) Δ id →
      Scalar Δ (fun z => u z.1) (fun z => v z.1 z.2.val) →
      Scalar Δ (fun z => u z.1) (fun z => v z.1 (z.2.val+1))) :
    Scalar Γ u (fun i => v i (n i)) := by
  let w := fun i j => (u i).pack (v i j)
  apply Word.iterateFin (v := w) init hn _ ((s.degree.add (Num.const Γ 1)).add
    (s.degree.mul s.prime)) (fun i j _ => (u i).bound (v i j))
  exact step ⟨some,fun _ _ => rfl⟩ (Word.input ((Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)) none)

end GI.LogSquared.Wide.Wire.ModelPlay
end
