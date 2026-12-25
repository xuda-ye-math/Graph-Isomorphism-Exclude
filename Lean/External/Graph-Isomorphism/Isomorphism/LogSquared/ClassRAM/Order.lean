module

public import Isomorphism.LogSquared.ClassRAM.Made

@[expose] public section

/-! # Testing the local order on the actual image listing -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)} {D : ∀ i, Star.Listing (T i)} {B : α → ℕ}

theorem distinct_rows (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i)) (w : PermList Γ (fun i => (l i).elements.map (f i))) :
    PermList Γ (fun i => (Star.distinct (l i)).elements.map (f i)) := by
  apply Word.congr (QuarticProjection.dedup hn w)
  intro i
  simp only [Star.distinct,List.dedup_map_of_injective (inj i)]

theorem order [∀ i, Finite (T i)] (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i)) (w : PermList Γ (fun i => (l i).elements.map (f i))) :
    Num Γ (fun i => Nat.card (T i)) :=
  (distinct_rows hn inj l w).count.congr fun i => (List.length_map _).trans (Star.distinct_size (l i))

theorem within_test [∀ i, Finite (T i)] (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i)) (w : PermList Γ (fun i => (l i).elements.map (f i)))
    (b : Num Γ B) : Num Γ (fun i => bit (Nat.card (T i) ≤ B i)) := by
  apply ((order hn inj l w).iteLe b (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

end GI.LogSquared.Wide.Wire.ClassPlay
end
