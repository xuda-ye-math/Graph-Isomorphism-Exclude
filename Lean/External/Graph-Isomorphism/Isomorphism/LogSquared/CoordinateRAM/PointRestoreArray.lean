module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAxes

@[expose] public section

/-! # Write a prime-field matrix in the order of the two scalar products -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.RAM.ShortRead GI.RAM.Quartic

variable {p m n e : α → ℕ}

def ArrayRead (Γ : Formula.Context α) (m n e p : α → ℕ)
    (f : ∀ i, Fin (m i) × Fin (e i) → Fin (n i) × Fin (e i) → ZMod (p i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {a : β → α}, Inclusion Γ Δ a →
    ∀ (j : ∀ i, Fin (m (a i)) × Fin (e (a i))) (k : ∀ i, Fin (n (a i)) × Fin (e (a i))),
      Num Δ (fun i => (j i).1.val) → Num Δ (fun i => (j i).2.val) →
      Num Δ (fun i => (k i).1.val) → Num Δ (fun i => (k i).2.val) →
      Coeff Δ (fun i => f (a i) (j i) (k i))

theorem writeArray (hm : Num Γ m) (hn : Num Γ n) (he : Num Γ e)
    (f : ∀ i, Fin (m i) × Fin (e i) → Fin (n i) × Fin (e i) → ZMod (p i))
    (h : ArrayRead Γ m n e p f) :
    Word Γ (fun i => Coeff.matrix (axes (m i) (e i)) (axes (n i) (e i)) (f i)) := by
  let l := fun i => axes (m i) (e i)
  let w := fun i => axes (n i) (e i)
  let rows := fun i => (l i).length
  let cols := fun z : Σ i, Fin (rows i) => (w z.1).length
  let Δ := (Γ.bindFin rows).bindFin cols
  have inc : Inclusion Γ Δ (Sigma.fst ∘ Sigma.fst) := ⟨some ∘ some,fun _ _ => rfl⟩
  obtain ⟨u,v⟩ := axesRead hm he
  obtain ⟨s,t⟩ := axesRead hn he
  have r := h (Δ := Δ) (a := Sigma.fst ∘ Sigma.fst) inc (fun z => (l z.1.1).get z.1.2) (fun z => (w z.1.1).get z.2)
    (u.entries.liftFin cols) (v.entries.liftFin cols) (s.liftFin rows).entries
    (t.liftFin rows).entries
  exact Coeff.write_matrix (Γ := Γ) (p := p) (xs := l) (cs := w) (f := f) u.count
    (Coeff.write_vector (Γ := Γ.bindFin rows) (p := fun z => p z.1) (cs := fun z => w z.1)
      (v := fun z => f z.1 ((l z.1).get z.2)) (s.count.liftFin rows) r)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
