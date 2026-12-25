module

public import GIMachine.Quartic.Affine.Inspect.Center
public import GIMachine.Quartic.Affine.Scalars.Entry
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.SlotList

@[expose] public section

/-!
# Reading the relative centralizer and the slot size

The two adjacent lists of generators determine the relative centralizer.
Its prime-field rank is the field degree times the square of the slot
size. A bounded scan recovers that size, including singleton slots.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra

variable {α : Type} {Γ : Context α}

private theorem read_square {k n : α → ℕ} (hk : Num Γ k) (pos : ∀ i, 0 < k i)
    (hs : Num Γ (fun i => k i * n i ^ 2)) : Num Γ n := by
  let l := fun i => k i * n i ^ 2 + 1
  let f := fun i (z : Fin (l i)) => if k i * (z.val*z.val) = k i * n i ^ 2 then z.val else 0
  have hi := Num.finIndex Γ l
  have hl := hs.add (Num.const _ 1)
  have hw := Num.iteEq ((hk.liftFin l).mul (hi.mul hi)) (hs.liftFin l) hi (Num.const _ 0)
  apply (Num.sumFin hl (f := f) hw).congr
  intro i
  have he : n i < l i := Nat.lt_succ_of_le
    ((show n i ≤ n i ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_left _ (pos i)))
  let z : Fin (l i) := ⟨n i,he⟩
  rw [Finset.sum_eq_single z]
  · simp [f,z,sq]
  · intro y _ hy
    have hn : k i * (y.val*y.val) ≠ k i * n i ^ 2 := by
      intro e
      have hh := Nat.eq_of_mul_eq_mul_left (pos i) e
      apply hy
      apply Fin.ext
      change y.val = n i
      nlinarith
    exact ite_eq_right hn
  · simp

variable {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a)) (C : ∀ a, (M a).Chief)
    (i : ∀ a, Fin (C a).n)
    (lo : Image.PermList Γ (fun a => ((C a).level (i a).castSucc).gens.map (u a)))
    (hi : Image.PermList Γ (fun a => ((C a).level (i a).succ).gens.map (u a)))

include h v lo hi

theorem slotRows :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      ((C a).slotRows (i a))) :=
  h.endCentral _ _ (h.layerRows v _ hi) (h.layerRows v _ lo)

theorem slotList :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      (((C a).slotList (i a)).map (LinearMap.restrictScalars (ZMod (p a))))) :=
  (h.slotRows v C i lo hi).congr fun a => by rw [GI.Vector.Affine.Frame.Chief.slotList_rows]

theorem slotSize : Num Γ (fun a => (C a).nativeDim (i a)) := by
  have hn := Elimination.rank (p := p) (V := fun a => Module.End (ZMod (p a)) (M a).V)
    (fun a => (M a).coords.endomorphisms.tests) (fun a => (C a).slotRows (i a))
    h.prime h.endWidth (h.slotRows v C i lo hi)
  apply read_square (h.scalarBasis C).size ?_
  · apply hn.congr
    intro a
    rw [(M a).coords.endomorphisms.echelon_dimension,(C a).slotRows_rank]
  · intro a
    have hp := Module.finrank_pos (R := ZMod (p a)) (M := (M a).powerBase.K)
    rw [Module.finrank_eq_card_basis (C a).scalarBasis,Fintype.card_fin] at hp
    exact hp

end GI.RAM.First.Quartic.Inflation.Affine.Data
