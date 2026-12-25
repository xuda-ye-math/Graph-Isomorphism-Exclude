module

public import GIE.Race.Choice

@[expose] public section

/-! # Rejecting unaffordable candidates before allocating their tuple spaces -/

noncomputable section
namespace GIE.Race

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.LogSquared.Feedback GIE.Trees GIE.Anchors
open scoped Classical

variable {b t k s : α → ℕ} {f : α → Groups.Input}
open GIE.Parameters
variable {z : ∀ i, Key (f i)}

structure Digits (Γ : Context α) {f : α → Data} (z : ∀ i, Key (f i)) : Prop where
  degree : Num Γ (fun i => threshold (z i))
  width : Num Γ (fun i => Race.width (z i))
  length : Num Γ (fun i => Race.length (z i))

theorem split (a : Groups.Input.Known Γ f) (h : Num Γ (fun i => (z i).val)) :
    Digits Γ (f := f) z := by
  let d i := axis (f i)
  have g : Num Γ d := a.order.add (.const _ 6)
  obtain ⟨p,q⟩ := digits (m := d) (n := fun i => d i*d i) (j := z) (g.mul g) h
  obtain ⟨r,s⟩ := digits (m := d) (n := d) (j := fun i => (z i).modNat) g q
  exact ⟨p,r,s⟩

/-- Clipping to zero makes both capacity bounds unconditional. The
leading price test still rejects the candidate on that branch. -/
theorem screen (a : Groups.Input.Known Γ f) (hs : Num Γ s) (hp : Num Γ (fun i => 2^s i))
    (ht : Num Γ t) (hb : Num Γ b) (hk : Num Γ k) :
    Truth Γ (fun i => score (f i).order (t i) (k i) ≤ s i ∧
      Successful (f i).G (f i).H (t i) (b i) (k i)) := by
  let P i := score (f i).order (t i) (k i) ≤ s i
  let j i := if P i then k i else 0
  have test : Truth Γ P := at_most (score_num a.order ht hk) hs
  have v : Num Γ j := test.number hk (.const _ 0)
  have w (i) : j i * Nat.clog 2 ((f i).order + 2) ≤ s i := by
    unfold j
    split
    · next h => exact (Nat.le_add_left ..).trans h
    · simp
  have small (i) (r : ℕ) (h : r ≤ (f i).order) : j i * Nat.clog 2 (r+2) ≤ s i :=
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (Nat.add_le_add_right h 2))).trans (w i)
  have l := capacity (s := s) a.r v hp (fun i => small i _ (le_max_left ..))
  have r := capacity (s := s) a.s v hp (fun i => small i _ (le_max_right ..))
  apply (test.both (successful_test a ht hb v l r)).iff
  intro i
  exact and_congr_right fun p => by rw [show j i = k i from ite_eq_left p]

theorem count_num (a : Groups.Input.Known Γ f) : Num Γ (fun i => count (f i)) :=
  Triples.count_num (a.order.add (.const _ 6))

theorem table (a : Groups.Input.Known Γ f) (hs : Num Γ s) (hp : Num Γ (fun i => 2^s i)) :
    Truth (Γ.bindFin (fun i => count (f i))) (fun z => live (f z.1) (s z.1) z.2) := by
  let m i := count (f i)
  have g := a.lift m
  have d := split (f := fun z : Pos m => f z.1) (z := Sigma.snd) g (Num.finIndex Γ m)
  exact screen g (hs.liftFin m) (hp.liftFin m) d.degree d.width d.length

theorem exists_test (a : Groups.Input.Known Γ f) (hs : Num Γ s) (hp : Num Γ (fun i => 2^s i)) :
    Truth Γ (fun i => found (f i) (s i)) :=
  Truth.any (F := fun i => live (f i) (s i)) (count_num a) (table a hs hp)

theorem chosen_num (a : Groups.Input.Known Γ f) (hs : Num Γ (fun i => stop (f i)))
    (hp : Num Γ (fun i => 2^stop (f i))) :
    Digits Γ (f := f) (fun i => winner (f i)) :=
  split (f := f) (z := fun i => winner (f i)) a
    (first_num (Q := fun i => live (f i) (stop (f i))) (fun i => at_stop (f i))
      (count_num a) (table a hs hp))

end GIE.Race
