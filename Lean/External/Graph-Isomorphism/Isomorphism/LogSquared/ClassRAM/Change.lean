module

public import Isomorphism.LogSquared.ClassRAM.Kept

@[expose] public section

/-! # Deciding a strict drop from the two membership tests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open CosetPlay
variable {G X : Type} [Group G] [DecidableEq X] {B : ℕ}
    (D : Star.Listing G) (τ : RightAction G X)

theorem strict_iff (l : List X) (j : Fin l.length) :
    changes D τ l j = true ↔
      ¬ ∀ g ∈ D.elements, g ∈ (edgeAt τ l j).high.group → g ∈ (edgeAt τ l j).low.group := by
  let e := edgeAt τ l j
  let := D.finite
  unfold changes
  rw [decide_eq_true_eq]
  constructor
  · intro hn h
    have he : e.low.group = e.high.group := le_antisymm e.le (fun g hg => h g (D.all g) hg)
    exact hn (congrArg (fun U : Star.Node G => (U.points D).length) (Star.Node.equal he))
  intro h he
  have eq := e.le.eq_or_lt.resolve_right fun ht => (e.low.decreases D e.high ht).ne he.symm
  exact h fun _ _ hg => eq.ge hg

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)} {D : ∀ i, Star.Listing (T i)} {B : α → ℕ}

omit [∀ i, DecidableEq (T i)] in
theorem changed {Y : α → Type} [∀ i, DecidableEq (Y i)]
    (A : ∀ i, Star.Listing (T i)) (σ : ∀ i, RightAction (T i) (Y i)) (l : ∀ i, List (Y i))
    (j : ∀ i, Fin (l i).length)
    (n : Num Γ (fun i => (A i).elements.length))
    (lo : Num (Γ.bindFin fun i => (A i).elements.length)
      (fun i => bit ((A i.1).elements.get i.2 ∈ (edgeAt (σ i.1) (l i.1) (j i.1)).low.group)))
    (hi : Num (Γ.bindFin fun i => (A i).elements.length)
      (fun i => bit ((A i.1).elements.get i.2 ∈ (edgeAt (σ i.1) (l i.1) (j i.1)).high.group))) :
    Num Γ (fun i => bit (changes (A i) (σ i) (l i) (j i) = true)) := by
  have b := First.Affine.Chart.Letters.every (l := fun i => (A i).elements)
    (p := fun i g => ¬ (g ∈ (edgeAt (σ i) (l i) (j i)).high.group ∧
      ¬ g ∈ (edgeAt (σ i) (l i) (j i)).low.group)) n (bit_not (bit_and hi (bit_not lo)))
  apply (bit_not b).congr
  intro i
  simp only [strict_iff,not_and,not_not]

end GI.LogSquared.Wide.Wire.ClassPlay
end
