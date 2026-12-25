module

public import GIMachine.Quartic.Affine.Spectral.Entry

@[expose] public section

/-!
# The exact line action test in the ambient basis
-/

noncomputable section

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

variable (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a)))

include h v hg

theorem ambientAction :
    Spectral.Table Γ (fun a => (C a).scalarBasis) (fun a => (M a).ambientRows)
      (fun a => Frame.Chief.ambientAction (M a) (g a)) := by
  have hp := h.endPack (fun a => (M a).action.act (g a))
    (h.evaluate (fun a => (v a).faithful) g hg).1
  apply Spectral.Table.make (h.scalarBasis C) (h.ambientLength C)
  intro β Δ e inc r s hr hs
  have w := h.pull e inc.port inc.value
  exact (w.nativeChart (fun z => C (e z))).matrix_entry w.basis
    (T := fun z => (M (e z)).powerBase.representation.act (g (e z))) (hp.weaken inc)
    (r := r) (s := s) (At.fin hr) (At.fin hs)

open scoped Classical

variable [∀ a, Nontrivial (M a).V]

include lo hi ha

theorem planeMoves {i k : ∀ a, Fin ((C a).planeRows (j a) (ha a)).length}
    (hi' : Num Γ (fun a => (i a).val)) (hk : Num Γ (fun a => (k a).val)) :
    Num Γ (fun a => bit ((moves (M a).ambientRows (Frame.Chief.ambientAction (M a) (g a))
      (((C a).planeRows (j a) (ha a)).get (i a))
      (((C a).planeRows (j a) (ha a)).get (k a))).run arithmetic = true)) :=
  Spectral.Table.moves (h.scalarBasis C) (h.ambientLength C)
    (fun a => (M a).ambientRows_spec) (h.ambientAction v C g hg)
    (h.planeMatrix v C j ha lo hi (i := i) hi') (h.planeMatrix v C j ha lo hi (i := k) hk)

end GI.RAM.First.Quartic.Inflation.Affine.Data

