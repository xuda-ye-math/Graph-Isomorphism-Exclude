module

public import Isomorphism.LogSquared.CoordinateRAM.CoverBalls

@[expose] public section

/-! # Choose the first successful index of a function-backed list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

namespace CoverPlay

open GI.LogSquared.Coordinates.Native.Peel
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine
open scoped commutatorElement

theorem firstOfFn {n : α → ℕ} {T : α → Type} {f : ∀ i, Fin (n i) → T i}
    {q : ∀ i, T i → Bool} {g : ∀ i, T i} (hn : Num Γ n)
    (hq : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ r : ∀ z, Fin (n (e z)), Num Δ (fun z => (r z).val) →
      Num Δ (fun z => bit (q (e z) (f (e z) (r z)) = true)))
    (he : ∀ i, (List.ofFn (f i)).find? (q i) = some (g i)) :
    ∃ j : ∀ i, Fin (n i), Num Γ (fun i => (j i).val) ∧ ∀ i, f i (j i) = g i := by
  let l := fun i => List.ofFn (f i)
  let k := fun i => (l i).length
  have hk : Num Γ k := hn.congr fun i => List.length_ofFn.symm
  have hw : Num (Γ.bindFin k) (fun z => bit (q z.1 ((l z.1).get z.2) = true)) := by
    refine (hq Sigma.fst (Δ := Γ.bindFin k) ⟨some,fun _ _ => rfl⟩
      (fun z => z.2.cast List.length_ofFn) (Num.finIndex Γ k)).congr ?_
    intro z
    simp [l]
    rfl
  obtain ⟨j,hj,e⟩ := Image.find_some (l := l) (q := q) hk hw he
  refine ⟨fun i => (j i).cast List.length_ofFn,hj,fun i => ?_⟩
  have h := e i
  simp [l] at h
  exact h

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
