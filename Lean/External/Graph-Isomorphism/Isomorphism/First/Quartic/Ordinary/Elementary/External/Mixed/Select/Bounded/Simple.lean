module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bounded.Compare

@[expose] public section

/-!
# Schreier generators of the two subgroups from a simple image

The first subgroup is the kernel of the surjection. For the second
one, the Sylow scan takes place in the regular image and the subgroup
test is then pulled back to the original letters.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

variable {α : Type} {Γ : Formula.Context α} {G H : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    {u : ∀ i, G i →* Perm (n i)} {f : ∀ i, G i →* H i}

structure Flagged (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (n i))
    {cap : α → ℕ} (D : ∀ i, Selection.Supplied (G i) (cap i)) : Prop where
  lower : PermList Γ (fun i => (D i).ks.map (u i))
  upper : PermList Γ (fun i => (D i).vs.map (u i))

namespace Bounded

variable [∀ i, Finite (G i)] [∀ i, Group.IsPerfect (G i)]
    {cap : α → ℕ} (s : ∀ i, List (G i)) (gen : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ n) (hb : Num Γ cap) (hs : PermList Γ (fun i => (s i).map (u i)))
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [∀ i, IsSimpleGroup (H i)]

include hn hb hs

theorem simple (onto : ∀ i, Function.Surjective (f i))
    (xs : ∀ i, List (H i)) (hx : ∀ i x, x ∈ xs i) (hc : ∀ i, Nat.card (H i) ≤ cap i)
    (hr : Read Γ u f xs) :
    Flagged Γ u (fun i => Selection.simpleFlag (s i) (gen i) (f i) (onto i)
      (xs i) (hx i) (hc i)) := by
  obtain ⟨v,hv,into,h⟩ := hr
  constructor
  · have hi : ∀ i, (f i).ker.index ≤ cap i := by
      intro i
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (onto i)).toEquiv]
      exact hc i
    exact Solvable.Selection.small_word (fun i => (f i).ker) u s
      (fun i g => decide (f i g = 1))
      (fun _ _ => decide_eq_true_iff.trans MonoidHom.mem_ker.symm) hn hb hs hi
      (Compares.kernel (compares_of_convert v hv into h.degree))
  · let l := fun i => Selection.Scan.pgens (Nat.minFac (Fintype.card (H i))) (xs i)
    let K := fun i => (listGroup (l i)).comap (f i)
    have hi : ∀ i, (K i).index ≤ cap i := by
      intro i
      rw [show K i = _ from rfl,Subgroup.index_comap_of_surjective _ (onto i)]
      exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans
        ((listGroup (l i)).index_mul_card.le.trans (hc i))
    exact Solvable.Selection.small_word K u s
      (fun i g => decide (f i g ∈ Selection.elements (l i)))
      (fun i g => decide_eq_true_iff.trans (Selection.listed (l i) (f i g))) hn hb hs hi
      (comap_matches v hv into h.degree l h.pgens)

end Bounded
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

