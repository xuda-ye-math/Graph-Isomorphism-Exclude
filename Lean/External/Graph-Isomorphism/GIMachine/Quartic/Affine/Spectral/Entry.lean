module

public import GIMachine.Quartic.Affine.Spectral.Prepare

@[expose] public section

/-!
# Reading one projector entry by its two quadruple indices
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem At.four {r : ∀ i, Four (Fin (n i))} (hn : Num Γ n)
    (a : Num Γ (fun i => (r i).1.1.val)) (b : Num Γ (fun i => (r i).1.2.val))
    (c : Num Γ (fun i => (r i).2.1.val)) (d : Num Γ (fun i => (r i).2.2.val)) :
    At Γ (fun i => fourRows (List.finRange (n i))) r := by
  have hl : Num Γ (fun i => (List.finRange (n i)).length) :=
    hn.congr fun _ => List.length_finRange.symm
  have w := At.ofFin (r := fun i => (r i).1.1) a
  have x := At.ofFin (r := fun i => (r i).1.2) b
  have y := At.ofFin (r := fun i => (r i).2.1) c
  have z := At.ofFin (r := fun i => (r i).2.2) d
  exact (w.pair x hl).pair (y.pair z hl) (productLength hl hl)

end GI.RAM.Quartic.Spectral

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra Image
open GI.Vector.Coordinates.Decompose.Effective GI.RAM.Quartic.Spectral

variable {α : Type} {Γ : Context α} {m : α → ℕ}
variable {p d : α → ℕ} [∀ a, Fact (p a).Prime] {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a)) (C : ∀ a, (M a).Chief)
    (j : ∀ a, (C a).otherSlots) (ha : ∀ a, 2 ≤ (C a).nativeDim (j a).val)
    (lo : PermList Γ (fun a => ((C a).lower (j a).val).gens.map (u a)))
    (hi : PermList Γ (fun a => ((C a).upper (j a).val).gens.map (u a)))

variable [∀ a, Nontrivial (M a).V]

include h v lo hi ha

theorem planeEntry {i : ∀ a, Fin ((C a).planeRows (j a) (ha a)).length}
    (hi' : Num Γ (fun a => (i a).val))
    {r s : ∀ a, Four (M a).ambientIndex}
    (hr₁ : Num Γ (fun a => (r a).1.1.val)) (hr₂ : Num Γ (fun a => (r a).1.2.val))
    (hr₃ : Num Γ (fun a => (r a).2.1.val)) (hr₄ : Num Γ (fun a => (r a).2.2.val))
    (hs₁ : Num Γ (fun a => (s a).1.1.val)) (hs₂ : Num Γ (fun a => (s a).1.2.val))
    (hs₃ : Num Γ (fun a => (s a).2.1.val)) (hs₄ : Num Γ (fun a => (s a).2.2.val)) :
    Word Γ (fun a => Elimination.row (Coordinates.fromBasis (C a).scalarBasis).tests
      (((C a).planeRows (j a) (ha a)).get (i a) (r a) (s a))) := by
  have n := (h.nativeChart C).size
  exact Spectral.Table.entry (h.planeMatrix v C j ha lo hi (i := i) hi')
    (h.scalarBasis C) (fourthLength (h.ambientLength C))
    (At.four (r := r) n hr₁ hr₂ hr₃ hr₄) (At.four (r := s) n hs₁ hs₂ hs₃ hs₄)

end GI.RAM.First.Quartic.Inflation.Affine.Data

