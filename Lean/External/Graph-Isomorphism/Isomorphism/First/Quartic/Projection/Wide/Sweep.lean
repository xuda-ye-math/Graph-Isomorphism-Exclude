module

public import Isomorphism.First.Quartic.Projection.Wide.Filter
public import Isomorphism.First.Quartic.Projection.Wide.Recover
public import Isomorphism.First.Quartic.Projection.Wide.Return
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Iterating the affine comparisons

Initially the correlated list comes from paired sifting. All later
lists use at most the square of four times the source degree.
A single reserve therefore covers the initial word and every later
iteration, including empty answers.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula ShortRead.Second

section Bound

variable {d : ℕ} (t : TopQuestion d) (m : t.Matched)

def capacity :=
  let n := t.points+t.points
  let l := (4*t.points)^2
  let p := Payload.permBound n
  (Cyclic.pairs t m.data).length + (l + 1 + l*p + p + 1)

theorem limit (i : ℕ) :
    (Cyclic.pairs t (m.sweep i).data).length ≤ capacity t m := by
  cases i with
  | zero => exact Nat.le_add_right _ _
  | succ i =>
    apply le_trans _ (Nat.le_add_left _ _)
    let n := t.points+t.points
    let l := (4*t.points)^2
    let p := Payload.permBound n
    unfold Cyclic.pairs ShortRead.Pullback.reply
    cases h : (m.sweep (i+1)).data.answer with
    | none => exact Nat.le_add_left 1 _
    | some b =>
      let v := b.project (Wreath.square t.faithful)
      have hv : v.generators.length ≤ l := by
        rw [show v.generators = b.generators.map (Wreath.square t.faithful) from rfl,
          List.length_map]
        exact m.sweep_length i b h
      have hs := (Codec.permutation n).list_length_le v.generators p
        (fun g _ => Codec.permutation_length_le g)
      change (true :: (((Codec.permutation n).list.put v.generators) ++
        ((Codec.permutation n).put v.rep))).length ≤ _
      rw [List.length_cons,List.length_append]
      exact Nat.add_le_add_right (Nat.add_le_add
        (hs.trans (Nat.add_le_add (Nat.add_le_add_right hv _) (Nat.mul_le_mul_right _ hv)))
        (Codec.permutation_length_le _)) _

theorem reserve {N : ℕ} (h : t.measure ≤ N) : 2^t.q ≤ projectedCap d N := by
  have hn := t.min_measure.trans h
  exact (Nat.pow_le_pow_right (by decide) t.short).trans
    ((Scales.mk d).W_le_F.trans (Nat.le_mul_of_pos_right _ (by omega)))

end Bound

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}
    {m : ∀ a, (t a).Matched}

theorem capacity_num (hn : Num Γ (fun a => (t a).points))
    (hr : Word Γ (fun a => Cyclic.pairs (t a) (m a).data)) :
    Num Γ (fun a => capacity (t a) (m a)) := by
  have n := hn.add hn
  have one := Num.const Γ 1
  have p := (n.add one).add (n.mul (n.add one))
  have l := First.Cap.fixed_power ((Num.const Γ 4).mul hn) 2
  exact hr.length.add ((((l.add one).add (l.mul p)).add p).add one)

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
      (fun z => Nat.succ_pos _) hb (fun z => reserve _ (hs z.1)) (Word.input Δ none)
  have done := Word.iterateFin (v := v) hr count next (capacity_num (t := t) (m := m) hn hr)
    (fun a i _ => limit (t a) (m a) i)
  exact Cyclic.finish (t := t) (fun a => (m a).finalPairs) hn done

theorem sweep : Sweep := by
  have hc : Word ports (fun x => capped x.N x.t) := Word.input ports true
  have hr : Word ports (fun x => answer x.t.plain x.r) := Word.input ports false
  have p := (parse_project (d := Trial.d) (N := Trial.N) (t := Trial.t)
    (parse_capped (d := Trial.d) (N := Trial.N) (t := Trial.t) hc).2).2
  have start := recover (d := Trial.d) (t := Trial.t) p Trial.r hr
  exact iterate (d := Trial.d) (N := Trial.N) (t := Trial.t)
    (m := fun x => x.t.matched x.good.1) hc Trial.h start

end GI.RAM.QuarticProjection.Wide
