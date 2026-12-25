module

public import GIMachine.Quartic.Affine.Scalars.Equations
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-!
# Selecting the same nonzero slot lift on the machine

The kernel basis cannot be empty at a nonsingleton slot. This makes the
first basis row accessible without a conditional or a choice of a row.
The resulting word also describes the unique lift over the commutant.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.Vector.Coordinates.ChiefSection.Action GI.ChiefStep

private theorem first_eq {A : Type} [Zero A] {xs : List A} (h : 0 < xs.length) :
    xs.get ⟨0,h⟩ = xs.headD 0 := by
  cases xs with
  | nil => contradiction
  | cons => rfl

variable {α : Type} {Γ : Context α}
variable {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a)) (C : ∀ a, (M a).Chief)
    (i : ∀ a, Fin (C a).n)
    (lo : Image.PermList Γ (fun a => ((C a).level (i a).castSucc).gens.map (u a)))
    (hi : Image.PermList Γ (fun a => ((C a).level (i a).succ).gens.map (u a)))

    (ha : ∀ a, 2 ≤ (C a).nativeDim (i a))
    (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a)))

include h v lo hi ha hg

set_option maxHeartbeats 750000 in
theorem implementation : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests
    ((C a).implementation (i a) (g a))) := by
  have hinv : Scan.Table Γ (fun a => u a (g a)⁻¹) := by
    apply Word.congr (hg.inv h.degree)
    intro a
    simp only [map_inv]
  have hp := h.endPack (fun a => (M a).action.act (g a))
    (h.evaluate (fun a => (v a).faithful) g hg).1
  have hn := h.endPack (fun a => (M a).action.act (g a)⁻¹)
    (h.evaluate (fun a => (v a).faithful) (fun a => (g a)⁻¹) hinv).1
  let b := fun a => (C a).slotRows (i a)
  let ds := fun a => (M a).coords.endomorphisms.tests
  let k := fun a => kernelRows (b a) (liftTests (M a).action (g a) (b a) (M a).coords.endomorphisms)
  let l := fun a => echelon (k a) (ds a)
  have hk := h.liftKernel g hp hn b (h.slotRows v C i lo hi)
  have hw := Elimination.echelon ds k h.prime h.endWidth hk
  have eq : ∀ a, (C a).implementation (i a) (g a) = (l a).headD 0 := by
    intro a
    unfold GI.Vector.Affine.Frame.Chief.implementation selected solveLift
    rw [Query.run_bind,RowProgram.kernel_run,RowProgram.extract_run]
  have hl : ∀ a, 0 < (l a).length := by
    intro a
    by_contra! hn
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    obtain ⟨T,ht,hnz,_⟩ := (C a).implementation_spec (i a) (g a) (ha a)
    rw [eq,he] at ht
    exact hnz (LinearMap.ext fun w => LinearMap.congr_fun ht w)
  apply (Elimination.row_at (xs := l) (cs := ds) h.endWidth hw
    (i := fun a => ⟨0,hl a⟩) (Num.const Γ 0)).congr
  intro a
  rw [first_eq,eq]

theorem nativeLift : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests
    (((C a).nativeLift (i a) (g a) (ha a)).restrictScalars (ZMod (p a)))) := by
  apply (h.implementation v C i lo hi ha g hg).congr
  intro a
  rw [GI.Vector.Affine.Frame.Chief.nativeLift_read]

end GI.RAM.First.Quartic.Inflation.Affine.Data
