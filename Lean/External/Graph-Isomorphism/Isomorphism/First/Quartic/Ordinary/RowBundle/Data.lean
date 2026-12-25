module

public import Isomorphism.First.Quartic.Ordinary.RowBundle.Components

@[expose] public section

/-!
# The grouped input to the final table

A point belongs to the fiber of a head if at least one row in
that component contains the point. Scanning all original rows
also yields the correct empty fibers for the unused labels.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d m s k n a l : α → ℕ}
    {G Q : α → Type} [∀ b, Group (G b)] [∀ b, Group (Q b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}
    {A : ∀ b, Parts (t b).S.rows (Fin (l b))}

namespace Data

variable (h : Data Γ t) (hr : Regions Γ A)
include h hr

theorem componentAt (i : ∀ b, Fin (k b)) (x : ∀ b, Fin (n b))
    (hi : Num Γ (fun b => (i b).val)) (hx : Num Γ (fun b => (x b).val)) :
    Num Γ (fun b => bit (((t b).bundle (A b)).incidence (i b) (x b) = true)) := by
  have hj := Num.finIndex Γ k
  have hh := (hr.liftFin k).head Sigma.snd hj
  have hv := (h.liftFin k).inFiber Sigma.snd hj (fun z => x z.1) (hx.liftFin k)
  apply (First.Quartic.LabelScheme.bit_exists
    (q := fun b j => (A b).head j = i b ∧ x b ∈ (t b).S.fiber j)
    h.rowCount (bit_and (sameIndex hh (hi.liftFin k)) hv)).congr
  intro b
  rw [Linked.Input.incidence_eq]
  rfl

theorem bundle :
    Data Γ (fun b => (t b).bundle (A b)) := by
  refine ⟨h.parameter,h.degree,h.topDegree,h.rowCount,h.pointCount,h.cover,h.top,
    h.numbered,hr.pushedList (fun b => (t b).numbered.gens) h.rows,h.points,h.source,h.target,?_⟩
  let v := fun z : Σ b, Fin (k b) => n z.1
  apply square (f := fun b => ((t b).bundle (A b)).incidence) h.rowCount h.pointCount
  exact ((h.liftFin k).liftFin v).componentAt ((hr.liftFin k).liftFin v) (fun z => z.1.2)
    Sigma.snd ((Num.finIndex Γ k).liftFin v) (Num.finIndex (Γ.bindFin k) v)

end Data
end GI.RAM.Quartic.Focus

