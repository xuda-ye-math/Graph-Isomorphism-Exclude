module

public import Isomorphism.SingleExponential.Auxiliary.Site.Active

@[expose] public section

/-!
# Displaying the two nested cuts

The inner mask stops at the first prefix of width at least a
third of the degree after omitting the active factor. The outer
mask reinserts that factor. The prefix search includes both ends.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {k : α → ℕ} {d : ∀ i, Forest.Display (w i).x (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}

private theorem less {m n : α → ℕ} (a : Num Γ m) (b : Num Γ n) :
    Num Γ (fun i => bit (m i < n i)) := by
  apply (a.iteLt b (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem complement (hk : Num Γ k) (hr : SetWord Γ r) :
    SetWord Γ (fun i => (r i)ᶜ) := by
  apply SetWord.make hk
  exact (bit_not ((hr.liftFin k).mem Sigma.snd (Num.finIndex Γ k))).congr fun _ =>
    congrArg bit (propext Finset.mem_compl.symm)

theorem initial_segment (hk : Num Γ k) (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val))
    {n : α → ℕ} (hn : Num Γ n) : SetWord Γ (fun i => Parts.before (j i) (n i)) := by
  have f := Num.finIndex Γ k
  apply SetWord.make hk
  apply (bit_and (bit_not (bit_eq_num f (hj.liftFin k))) (less f (hn.liftFin k))).congr
  intro z
  rw [Parts.before_iff,Fin.val_inj]

private theorem first_stop {K : α → Type} [∀ i, Group (K i)] {s : α → ℕ}
    (p : ∀ i, Parts (K i) (s i) (Fin (k i))) (j : ∀ i, Fin (k i))
    (small : ∀ i l, 12 * (p i).n l ≤ s i) (hk : Num Γ k)
    (test : Num (Γ.bindFin fun i => k i + 1)
      (fun z => bit (s z.1 ≤ 3 * (p z.1).width (Parts.before (j z.1) z.2.val)))) :
    Num Γ (fun i => (p i).stop (j i) (small i)) := by
  let m := fun i => k i + 1
  let t := fun i => (⟨(p i).stop (j i) (small i),
    Nat.lt_succ_of_le ((p i).stop_le (j i) (small i))⟩ : Fin (m i))
  exact firstFin (n := m) (p := fun i l => s i ≤
    3 * (p i).width (Parts.before (j i) l.val)) (hk.add (Num.const _ 1)) test t
    (fun i => (p i).stop_spec (j i) (small i))
    (fun i _ hl => Nat.find_min (show ∃ r, s i ≤
      3 * (p i).width (Parts.before (j i) r) from ⟨k i,(p i).reaches (j i) (small i)⟩) hl)

namespace Visible

variable (h : Visible Γ w) (a : DomainWire.Listed Γ d)
    (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val))
include h a hj

theorem reached {n : α → ℕ} (hn : Num Γ n) :
    Num Γ (fun i => bit ((w i).j.charged.degree ≤
      3 * (d i).parts.width (Parts.before (j i) (n i)))) := by
  have v := show_union h a (initial_segment (DomainWire.Listed.count a) j hj hn)
  have m := (Shown.degree v).congr fun _ => Forest.Display.domain_size _ _
  exact (bit_not (less ((Num.const _ 3).mul m) h.display.degree)).congr fun _ =>
    congrArg bit (propext not_lt)

variable (small : ∀ i l, 12 * (d i).parts.n l ≤ (w i).j.charged.degree)

set_option maxHeartbeats 500000 in
theorem stop : Num Γ (fun i => (d i).parts.stop (j i) (small i)) := by
  let m := fun i => k i + 1
  have aa : DomainWire.Listed (Γ.bindFin m) (fun z => d z.1) := Word.liftFin a m
  have b := (h.liftFin m).reached (n := fun z => z.2.val) (k := fun z => k z.1) (d := fun z => d z.1) aa
    (fun z => j z.1) (hj.liftFin m) (Num.finIndex Γ m)
  exact first_stop (K := fun i => (w i).x.K) (s := fun i => (w i).j.charged.degree)
    (k := k) (fun i => (d i).parts) j small (DomainWire.Listed.count a) b

theorem inner : SetWord Γ (fun i => (d i).parts.inner (j i) (small i)) :=
  initial_segment (DomainWire.Listed.count a) j hj (h.stop a j hj small)

theorem outer : SetWord Γ (fun i => (d i).parts.outer (j i) (small i)) := by
  have inside := ((h.inner a j hj small).liftFin k).mem Sigma.snd (Num.finIndex Γ k)
  have eq := bit_eq_num (Num.finIndex Γ k) (hj.liftFin k)
  apply SetWord.make (DomainWire.Listed.count a)
  apply (bit_not (bit_and (bit_not eq) (bit_not inside))).congr
  intro z
  rw [Parts.outer,Finset.mem_insert,Fin.val_inj,← not_or,not_not]

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
