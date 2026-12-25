module

public import Isomorphism.SingleExponential.Projection.Linear.Job
public import Isomorphism.SingleExponential.Projection.Walk.Read
public import Isomorphism.First.Quartic.Projection.Listed.Compute

@[expose] public section

/-!
# Visible bounds and the initial and final words

The cap already covers all subsets of the short position domain.
The loop counter is five times the sixth power of that subset count.
An immutable copy of the entry packet supplies both endpoint groups
on every iteration and retains the success tag for the final selection.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear.Job

open GI.Faithful GI.Faithful.Layer ShortRead Formula
open GI.RAM.Quartic.Aligned.Common

variable {i : ℕ} {α : Type} {Γ : Context α} (x : α → Job i)

theorem subsets (x : Job i) : 2^x.t.q ≤ GI.SingleExponential.Inflation.reserve x.d x.N := by
  have hn := x.t.min_measure.trans x.h.1
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) x.t.short).trans
    (Nat.le_mul_of_pos_right _ (by omega))

theorem unpack (h : Word Γ (fun a => (x a).input)) :
    Word Γ (fun a => capped (x a).N (x a).t) ∧
    Word Γ (fun a => slice (x a).B) ∧ Word Γ (fun a => slice (x a).U) ∧
    Word Γ (fun a => Cyclic.pairs (x a).t (x a).z.data) :=
  read_payload (N := fun a => (x a).N) (t := fun a => (x a).t)
    (B := fun a => (x a).B) (U := fun a => (x a).U) (z := fun a => (x a).z) h

theorem data (h : Word Γ (fun a => (x a).input)) :
    Listed.Data Γ (fun a => (x a).M) := by
  let t := fun a => (x a).t
  let N := fun a => (x a).N
  obtain ⟨hc,hp⟩ := parse_capped (N := N) (t := t) (unpack x h).1
  have p := (parse_project (N := N) (t := t) hp).2
  exact ⟨Cyclic.points_num (t := t) p,p.blocks,⟨_,hc,fun a => (x a).subsets⟩,
    Listed.Spread.visible _ (fun a => Listed.Spread.outer_model (t a)) p.blocks⟩

theorem argument (h : Word Γ (fun a => (x a).input)) :
    Word Γ (fun a => (x a).M.coset (x a).arg) := by
  let hn := (data x h).hn
  exact Pullback.content (fun a => Wreath.square (x a).t.faithful)
    (fun a => (x a).z.data.answer) (hn.add hn) (unpack x h).2.2.2

theorem start (h : Word Γ (fun a => (x a).input)) : Word Γ (fun a => (x a).word 0) :=
  Listed.Parts.frame h (Listed.initial_word (fun a => (x a).M) (fun a => (x a).arg)
    (data x h).hq (argument x h))

theorem steps (D : Listed.Data Γ (fun a => (x a).M)) : Num Γ (fun a => (x a).count) := by
  obtain ⟨B,hB,hb⟩ := D.hc
  have h := (First.Cap.capped hB D.hq).congr fun a => min_eq_right (hb a)
  apply ((Num.const Γ 5).mul (First.Cap.fixed_power h 6)).congr
  intro a
  rw [count,← pow_mul,Nat.mul_comm _ 6]

theorem width (h : Word Γ (fun a => (x a).input)) :
    ∃ W, Num Γ W ∧ ∀ a m, m ≤ (x a).count → ((x a).word m).length ≤ W a := by
  have D := data x h
  obtain ⟨B,hB,hb⟩ := D.hc
  obtain ⟨C,hC,limit⟩ := Cyclic.size_bound (fun a => (x a).M) (fun a => (x a).L)
    (fun a => (x a).arg) D.hn D.hq hB hb (argument x h) (steps x D)
  refine ⟨_,(Fields.frame_word h).length.add hC,?_⟩
  intro a m hm
  rw [word,block,List.length_append]
  exact Nat.add_le_add_left (limit a m hm) _

theorem finish (h : Word Γ (fun a => (x a).word (x a).count)) :
    Word Γ (fun a => (x a).output) := by
  unfold word block at h
  obtain ⟨header,body⟩ := Fields.split h
  let z := fun a => ((x a).M.custom (x a).L (x a).arg).answer
  have hw := Listed.answer_word (fun a => (x a).M) z
    (body.congr fun a => congrArg (x a).M.encode (x a).last)
  have short := Listed.Merge.shorten (fun a => (x a).M) z (data x header).hn hw
  exact ((unpack x header).2.2.2.iteTop short (Word.bit _ false)).congr
    fun a => (x a).select

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear.Job
