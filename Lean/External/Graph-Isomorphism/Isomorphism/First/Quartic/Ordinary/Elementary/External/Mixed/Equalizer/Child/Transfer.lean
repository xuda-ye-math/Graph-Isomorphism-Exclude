module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Slots
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Pivot

@[expose] public section

/-!
# Moving between the two permutation tables

The forward scan locates the unique retained index of the image of
a retained point. The inverse scan restores omitted points as fixed
points. In the latter direction, an empty prefix needs no special case.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

namespace Slots

variable {α β : Type} {Γ : Formula.Context α} {n k b : α → ℕ}
    {f : ∀ i, Fin (k i) ↪ Fin (n i)}
    {p : ∀ i, Perm (n i)} {q : ∀ i, Perm (k i)}
    (h : Slots Γ f)

include h

theorem preimage {j : ∀ i, Fin (k i)}
    (hj : Num Γ (fun i => (f i (j i)).val)) :
    Num Γ (fun i => (j i).val) := by
  apply Solvable.uniqueValue h.count (fun i => (j i).isLt)
  have hi := (h.liftFin k).image (j := Sigma.snd) (Num.finIndex Γ k)
  apply (Anchor.equal hi (hj.liftFin k)).congr
  intro z
  rw [Fin.val_inj,(f _).injective.eq_iff,Fin.val_inj]

theorem restrict (hp : Scan.Table Γ p) (he : ∀ i j, p i (f i j) = f i (q i j)) :
    Scan.Table Γ q := by
  apply Scan.table h.count
  have H := h.liftFin k
  apply H.preimage (j := fun z => q z.1 z.2)
  have hi := H.image (j := Sigma.snd) (Num.finIndex Γ k)
  apply ((hp.liftFin k).apply (j := fun z => f z.1 z.2) hi).congr
  intro z
  rw [he]

theorem extendAt (hq : Scan.Table Γ q) (he : ∀ i j, p i (f i j) = f i (q i j))
    (fix : ∀ i x, (∀ j, f i j ≠ x) → p i x = x)
    {j : ∀ i, Fin (n i)} (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (p i (j i)).val) := by
  let hit := fun i l => bit ((f i l).val = (j i).val)
  let H := h.liftFin k
  have htest := Anchor.equal (H.image (j := Sigma.snd) (Num.finIndex Γ k)) (hj.liftFin k)
  have hcount := h.count.sumFin (f := hit) htest
  have hq' := H.image (j := fun z => q z.1 z.2)
    ((hq.liftFin k).apply (j := Sigma.snd) (Num.finIndex Γ k))
  have target := h.count.sumFin (f := fun i l => hit i l * (f i (q i l)).val) (htest.mul hq')
  apply (hcount.iteEq (Num.const Γ 0) hj target).congr
  intro i
  by_cases hx : ∃ l, f i l = j i
  · obtain ⟨l,hl⟩ := hx
    have away : ∀ x, x ≠ l → hit i x = 0 :=
      fun x hne => bit_false (fun eq => hne ((f i).injective ((Fin.ext eq).trans hl.symm)))
    have at_l : hit i l = 1 := bit_true (congrArg Fin.val hl)
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) (fun x _ => away x),
      Finset.sum_eq_single_of_mem l (Finset.mem_univ _) (fun x _ hx => by rw [away x hx,zero_mul]),
      at_l,ite_eq_right one_ne_zero,one_mul,← hl,he]
  · push Not at hx
    have zero : ∀ x, hit i x = 0 := fun x => bit_false (fun eq => hx x (Fin.ext eq))
    rw [Finset.sum_eq_zero (fun x _ => zero x),ite_eq_left rfl,fix _ _ hx]

theorem extend (hq : Scan.Table Γ q) (he : ∀ i j, p i (f i j) = f i (q i j))
    (fix : ∀ i x, (∀ j, f i j ≠ x) → p i x = x) :
    Scan.Table Γ p := by
  apply Scan.table h.degree
  exact (h.liftFin n).extendAt (p := fun z => p z.1) (hq.liftFin n)
    (fun z => he z.1) (fun z => fix z.1) (j := Sigma.snd) (Num.finIndex Γ n)

end Slots
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

