module

public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Gate

@[expose] public section

/-!
# Selecting the crossing and its actual generators

Locate the first threshold crossing among all prefixes including the
empty prefix. Only at that position perform a complete search. Its
Schreier list uses the original degree and is bounded independently
of the order of the input group.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM

open Formula First First.Image
open GI.Faithful (Perm)
open GI.Position.Batches First.Quartic.Inflation First.Affine.Chart
open First.Quartic.LabelScheme GI.Auxiliary.SingleExponential.Components.Covering

variable {α : Type} {Γ : Context α} {s t : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

theorem cap_num {R : α → ℕ} (hs : Num Γ s) (hr : Num Γ R) :
    Num Γ (fun i => cap (s i) (R i)) := by
  have h := hs.mul hs
  have hm : Num Γ (fun i => max 1 (s i ^ 2)) := by
    apply (h.iteLt (Num.const _ 1) (Num.const _ 1) h).congr
    intro i
    rw [sq]
    split
    · exact (max_eq_left (le_of_lt ‹_›)).symm
    · exact (max_eq_right (not_lt.mp ‹_›)).symm
  exact hm.mul hr

variable [∀ i, Finite (G i)] (π : ∀ i, G i →* Perm (s i))
    (K : ∀ i, Subgroup (G i)) (k : ∀ i, List (K i)) (hk : ∀ i, listGroup (k i) = ⊤)
    (hs : Num Γ s) (hb : Num Γ (fun i => 2^s i))
    (hκ : PermList Γ (fun i => (k i).map ((π i).comp (K i).subtype)))
    (l : ∀ i, List (G i)) (hl : ∀ i, listGroup (l i) = ⊤)
    (hg : PermList Γ (fun i => (l i).map (π i))) {R : α → ℕ} (hr : Num Γ R)
    (hR : ∀ i, 1 ≤ R i) (hi : ∀ i, Function.Injective (π i))
    (he : ∀ i, R i ≤ (K i).index)
include hk hs hb hκ hl hg hr hR

theorem crossing_num :
    Num Γ (fun i => crossing (π i) (K i) (hi i) (he i)) := by
  let m := fun i => s i + 1
  let p := fun i (j : Fin (m i)) => R i ≤ (level (π i) (K i) j.val).index
  refine firstFin (n := m) (p := p) (hs.add (Num.const Γ 1)) ?_
    (fun i => position (π i) (K i) (hi i) (he i))
    (fun i => reaches _ _ (hi i) (he i))
    (fun i j e => not_le.mpr (before _ _ (hi i) (he i) (t := j.val) e))
  exact large (Γ := Γ.bindFin m) (G := fun z => G z.1) (s := fun z => s z.1)
    (t := fun z => z.2.val) (fun z => π z.1) (fun z => K z.1)
    (fun z => k z.1) (fun z => hk z.1) (hs.liftFin m) (hb.liftFin m)
    (Word.liftFin hκ m) (Num.finIndex Γ m) (fun z => l z.1) (fun z => hl z.1)
    (Word.liftFin hg m) (hr.liftFin m) (fun z => hR z.1)

theorem chosen_list :
    PermList Γ (fun i => (generators (π i) (hi i) (K i) (k i) (hk i) (l i) (he i)).map
      (π i)) := by
  have ht := crossing_num π K k hk hs hb hκ l hl hg hr hR hi he
  exact Solvable.Selection.small_word (fun i => chosen (π i) (K i) (hi i) (he i)) π l
    (fun i => gateTest (π i) _ (K i) (k i)) (fun i => gateTest_iff _ _ _ _ (hk i))
    hs (cap_num hs hr) hg (fun i => width _ _ _ _ (hR i))
    (gate_matches π K k hk hs hb hκ ht)

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
