module

public import GIMachine.First.Affine.Chart.Locate.Contract
public import GIMachine.First.Atom.Probe.Regular.Elements

@[expose] public section

/-!
# Reading a bounded order and computing the listing cap

The regular orbit of length at most the supplied cap gives the exact
subgroup order. Exponentiation by an arbitrary fixed natural number
preserves computability, so the absolute cutoff is kept symbolic.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Locate

open Formula Image Atom GI.Tables.Fixed.Recognition

theorem elements_count (v : View) (s : List v.G) (c : ℕ)
    (h : v.D.order s ≤ c) : (Service.elements s c).length = v.D.order s := by
  have : Finite v.G := Finite.of_injective _ v.faithful
  rw [v.D.order_eq] at h ⊢
  have le : (listGroup s : Set v.G) ⊆ ((Service.elements s c).toFinset : Set v.G) :=
    fun g hg => List.mem_toFinset.mpr ((Service.elements_iff s h g).mpr hg)
  have card := Set.ncard_mono le
  rw [Set.ncard_coe_finset] at card
  exact Nat.le_antisymm (Service.elements_bound s c)
    ((Nat.card_coe_set_eq (listGroup s : Set v.G)).le.trans
      (card.trans (List.toFinset_card_le _)))

variable {α : Type} {Γ : Context α}

theorem order_num (v : α → View) (s : ∀ a, List (v a).G) (c : α → ℕ)
    (hn : Num Γ (fun a => (v a).n)) (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hc : Num Γ c) (h : ∀ a, (v a).D.order (s a) ≤ c a) :
    Num Γ (fun a => (v a).D.order (s a)) := by
  have size (a) : Nat.card (listGroup (s a)) ≤ c a :=
    (v a).D.order_eq (s a) ▸ h a
  have l := Probe.Regular.elements v s c hn hs hc size
  apply l.count.congr
  intro a
  rw [List.length_map,elements_count (v a) (s a) (c a) (h a)]

theorem power {n : α → ℕ} (hn : Num Γ n) (b : ℕ) :
    Num Γ (fun a => n a ^ b) := by
  induction b with
  | zero => exact (Num.const Γ 1).congr fun _ => (pow_zero _).symm
  | succ b ih => exact (ih.mul hn).congr fun _ => (pow_succ _ _).symm

theorem listing_num {d n : α → ℕ} (hd : Num Γ d) (hn : Num Γ n) :
    Num Γ (fun a => listingBound (d a) (n a)) :=
  (power (hd.add (Num.const Γ 2)) cutoff).add (power ((Num.const Γ 2).mul hn) 4)

end GI.RAM.First.Affine.Chart.Locate
