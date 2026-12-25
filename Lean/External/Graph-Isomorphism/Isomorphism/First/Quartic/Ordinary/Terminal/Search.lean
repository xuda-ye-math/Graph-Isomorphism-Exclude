module

public import Isomorphism.First.Quartic.Projection.Listed.Program
public import Isomorphism.First.Quartic.Projection.Select
public import GIReduce.Bound.Layers.Terminal

@[expose] public section

/-!
# Replaying the terminal shortcuts with both option tags

The order test is performed before choosing the quotient listing.
On the other branch an inconclusive quick test invokes the two
bounded relative scans. A negative reply has two tags and remains
distinct from an inconclusive search.
-/

namespace GI.Quartic.Large.Linear.Engine.Terminal

open GI.Faithful GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
  GI.RAM.QuarticProjection GI.RAM.ShortRead.Second

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ i, TopQuestion (d i)}

def search {d : ℕ} (t : TopQuestion d) (N : ℕ) : Option t.Reply :=
  match t.quick with
  | some r => some r
  | none => t.scan (projectedCap d N)

theorem search_word (hd : Num Γ d) (h : Word Γ (fun i => project (N i) (t i)))
    (hb : Num Γ (fun i => projectedCap (d i) (N i))) :
    Word Γ (fun i => output (number (t i)) (search (t i) (N i))) := by
  have quick := choose_word (t := t) (N := N) hd h
  have scan := scan_word (t := t) (N := N) h hb
  apply (Word.iteTop quick scan ((Word.bit _ true).append
    (quick.drop (Num.const _ 1)))).congr
  intro i
  cases he : (t i).quick <;>
    simp only [GI.RAM.QuarticProjection.choose,search,he] <;> rfl

theorem replay (hd : Num Γ d) (h : Word Γ (fun i => project (N i) (t i)))
    (hb : Num Γ (fun i => projectedCap (d i) (N i)))
    (small : ∀ i, (t i).measure ≤ N i) :
    Word Γ (fun i => output (number (t i)) ((t i).tryTerminal (N i))) := by
  let test := fun i => (t i).J.order ≤ projectedCap (d i) (N i)
  have p := (parse_project (t := t) (N := N) h).2
  have mark := order_test (J := fun i => (t i).J) p.degree p.gens p.rels hb
  apply cases_word mark
  · let f := @Subtype.val α test
    have q (i : Subtype test) : 2^(t i.val).q ≤ projectedCap (d i.val) (N i.val) := by
      have hn := (by decide : 0 < 16).trans_le ((t i.val).min_measure.trans (small i.val))
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (t i.val).short).trans
        ((Scales.mk _).W_le_F.trans (Nat.le_mul_of_pos_right _ hn))
    have ans := Listed.word (t := fun i : Subtype test => t i.val) (N := fun i => N i.val)
      (h.reindex f) (hb.reindex f) (fun i => i.property)
      (fun i => (t i.val).visits_cap (small i.val)) q
    apply ((Word.bit _ true).append ans).congr
    intro i
    rw [TopQuestion.tryTerminal,ite_eq_left i.property]
    rfl
  · let f := @Subtype.val α (fun i => ¬test i)
    apply ((search_word (t := t) (N := N) hd h hb).reindex f).congr
    intro i
    rw [TopQuestion.tryTerminal,ite_eq_right i.property]
    rfl

end GI.Quartic.Large.Linear.Engine.Terminal
