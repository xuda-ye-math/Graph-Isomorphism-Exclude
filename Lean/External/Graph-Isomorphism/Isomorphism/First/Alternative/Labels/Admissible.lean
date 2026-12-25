module

public import Isomorphism.First.Alternative.Labels.Closure

@[expose] public section

/-!
# The admissibility test for a proposed block refinement

A column sum counts the width of the current class. For every
class whose square exceeds the degree, a witness must remain
outside the proposed subclass. Refinement itself is tested on each
ordered pair.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

open Formula GI.Service

theorem count_card {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (∑ i, mark (p i)) = Fintype.card {i // p i} := by
  have he (i : Fin n) : mark (p i) = if p i then 1 else 0 := by simp [mark]
  rw [Fintype.card_subtype]
  simp only [he,Finset.sum_boole,Nat.cast_id]

variable {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ a, Faithful.Input (d a)}
    {P Q : ∀ a, Partition (x a).domain} {i : ∀ a, Fin (x a).degree}

theorem width_num (h : Source Γ x) (hp : Grid Γ (fun a => (P a).r.r))
    (hi : Num Γ (fun a => (i a).val)) : Num Γ (fun a => (P a).width (i a)) := by
  let n := fun a => (x a).degree
  have t := (hp.liftFin n).read (h.degree.liftFin n) (i := Sigma.snd)
    (j := fun z => i z.1) (Num.finIndex Γ n) (hi.liftFin n)
  exact (Num.sumFin h.degree (f := fun a j => mark ((P a).r j (i a))) t.num).congr
    fun a => count_card (fun j => (P a).r j (i a))

theorem large_check (h : Source Γ x) (hp : Grid Γ (fun a => (P a).r.r))
    (hi : Num Γ (fun a => (i a).val)) : Check Γ (fun a => (P a).Large (i a)) := by
  have w := width_num h hp hi
  exact (Check.lt h.degree (w.mul w)).congr
    fun a => by rw [Partition.Large,Fintype.card_fin,pow_two]

theorem split_check (h : Source Γ x)
    (hp : Grid Γ (fun a => (P a).r.r)) (hq : Grid Γ (fun a => (Q a).r.r))
    (hi : Num Γ (fun a => (i a).val)) :
    Check Γ (fun a => ∃ y, (P a).r y (i a) ∧ ¬ (Q a).r y (i a)) := by
  let n := fun a => (x a).degree
  have hn := h.degree.liftFin n
  have cur := Num.finIndex Γ n
  have left := (hp.liftFin n).read hn (i := Sigma.snd) (j := fun z => i z.1) cur (hi.liftFin n)
  have right := (hq.liftFin n).read hn (i := Sigma.snd) (j := fun z => i z.1) cur (hi.liftFin n)
  exact Check.existsFin h.degree (p := fun a y => (P a).r y (i a) ∧ ¬ (Q a).r y (i a))
    (left.both right.neg)

theorem refines_check (h : Source Γ x)
    (hp : Grid Γ (fun a => (P a).r.r)) (hq : Grid Γ (fun a => (Q a).r.r)) :
    Check Γ (fun a => (Q a).r ≤ (P a).r) := by
  let n := fun a => (x a).degree
  let t : (Σ a, Fin (n a)) → ℕ := fun z => n z.1
  have hn := (h.degree.liftFin n).liftFin t
  have first := (Num.finIndex Γ n).liftFin t
  have last := Num.finIndex (Γ.bindFin n) t
  have lhs := ((hq.liftFin n).liftFin t).read hn (i := fun z => z.1.2) (j := Sigma.snd) first last
  have rhs := ((hp.liftFin n).liftFin t).read hn (i := fun z => z.1.2) (j := Sigma.snd) first last
  have one := Check.forallFin (h.degree.liftFin n)
    (p := fun z j => (Q z.1).r z.2 j → (P z.1).r z.2 j) (lhs.implies rhs)
  exact Check.forallFin h.degree (p := fun a i => ∀ j, (Q a).r i j → (P a).r i j) one

theorem admissible_check (h : Source Γ x)
    (hp : Grid Γ (fun a => (P a).r.r)) (hq : Grid Γ (fun a => (Q a).r.r)) :
    Check Γ (fun a => (P a).Admissible (Q a).r) := by
  let n := fun a => (x a).degree
  have cur := Num.finIndex Γ n
  have big : Check (Γ.bindFin n) (fun z => (P z.1).Large z.2) :=
    large_check (h.liftFin n) (P := fun z : Σ a, Fin (n a) => P z.1) (i := Sigma.snd)
      (hp.liftFin n) cur
  have cut : Check (Γ.bindFin n) (fun z => ∃ y, (P z.1).r y z.2 ∧ ¬ (Q z.1).r y z.2) :=
    split_check (h.liftFin n) (P := fun z : Σ a, Fin (n a) => P z.1)
      (Q := fun z : Σ a, Fin (n a) => Q z.1)
    (i := Sigma.snd) (hp.liftFin n) (hq.liftFin n) cur
  have all := Check.forallFin h.degree (p := fun a i => (P a).Large i →
    ∃ y, (P a).r y i ∧ ¬ (Q a).r y i) (big.implies cut)
  exact (refines_check (P := P) (Q := Q) h hp hq).both all

end GI.RAM.FrameTable.Labels
