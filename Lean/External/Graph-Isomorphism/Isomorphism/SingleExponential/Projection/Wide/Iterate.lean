module

public import Isomorphism.SingleExponential.Projection.Wide.Return
public import Isomorphism.First.Quartic.Projection.Wide.Sweep

@[expose] public section

/-!
# Iterating the affine comparisons

Initially the correlated list comes from paired sifting. All later
lists use at most the square of four times the source degree.
A single reserve therefore covers the initial word and every later
iteration, including empty answers.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Sweep

open GI.Faithful Formula ShortRead.Second

open GI.RAM.QuarticProjection.Wide (capacity_num limit filter recover)

theorem enough {d : ℕ} (t : TopQuestion d) {N : ℕ} (h : t.measure ≤ N) :
    2^t.q ≤ GI.SingleExponential.Inflation.reserve d N := by
  have hn := t.min_measure.trans h
  exact (Nat.pow_le_pow_right (by decide) t.short).trans
    (Nat.le_mul_of_pos_right _ (by omega))

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    {m : ∀ a, (t a).Matched}

theorem iterate (hc : Word Γ (fun a => capped (N a) (t a)))
    (hs : ∀ a, (t a).measure ≤ N a)
    (hr : Word Γ (fun a => Cyclic.pairs (t a) (m a).data)) :
    Word Γ (fun a => answer (t a) (m a).finish) := by
  let k := fun a => (t a).J.degree + 1
  let v := fun a i => Cyclic.pairs (t a) ((m a).sweep i).data
  let Δ := (Γ.bindFin k).adjoin (fun z => v z.1 z.2.val)
  have p := (parse_project (N := N) (t := t) (parse_capped (N := N) (t := t) hc).2).2
  have hn := Cyclic.points_num (t := t) p
  have count : Num Γ k := p.degree.add (Num.const Γ 1)
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    let x := fun z : Σ a, Fin (k a) => t z.1
    let n := fun z : Σ a, Fin (k a) => N z.1
    have input : Word Δ (fun z => capped (n z) (x z)) :=
      hc.pull Sigma.fst (fun i => some (some i)) (fun _ _ => rfl)
    obtain ⟨hb,h⟩ := parse_capped (N := n) (t := x) input
    have q := (parse_project (N := n) (t := x) h).2
    have j : Num Δ (fun z => z.2.val+1) :=
      ((Num.finIndex Γ k).pull id some (fun _ _ => rfl)).add (Num.const Δ 1)
    exact filter (t := x) (fun z => (m z.1).sweep z.2.val) q j
      (fun z => Nat.succ_pos _) hb (fun z => enough _ (hs z.1)) (Word.input Δ none)
  have done := Word.iterateFin (v := v) hr count next (capacity_num (t := t) (m := m) hn hr)
    (fun a i _ => limit (t a) (m a) i)
  exact Cyclic.finish (t := t) (fun a => (m a).finalPairs) hn done

theorem sweep : ReturnWord := by
  have hc : Word ports (fun x => capped x.N x.t) := Word.input ports true
  have hr : Word ports (fun x => answer x.t.plain x.r) := Word.input ports false
  have p := (parse_project (d := Trial.d) (N := Trial.N) (t := Trial.t)
    (parse_capped (d := Trial.d) (N := Trial.N) (t := Trial.t) hc).2).2
  have start := recover (d := Trial.d) (t := Trial.t) p Trial.r hr
  exact iterate (d := Trial.d) (N := Trial.N) (t := Trial.t)
    (m := fun x => x.t.matched x.good.1) hc Trial.h start

end GI.RAM.QuarticProjection.SingleExponential.Sweep
