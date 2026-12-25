module

public import GIMachine.First.Affine.Transversal.Compare

@[expose] public section

/-!
# Emitting the two synchronized images of each retained representative
-/

namespace GI.RAM.First.Affine.Transversal

open Formula Image GI.Tables

variable {α : Type} {Γ : Context α} {z : α → Job} {l : ∀ a, List (z a).H}

theorem fresh_bits (h : Data Γ z) (hl : Columns Γ z l) :
    Num (Γ.bindFin fun a => (l a).length)
      (fun b => bit ((z b.1).fresh (l b.1) b.2)) := by
  let m := fun a => (l a).length
  exact fresh_num (Γ := Γ.bindFin m) (z := fun b => z b.1) (l := fun b => l b.1)
    (h.liftFin m) (Scan.Batch.liftFin hl m) Sigma.snd (Num.finIndex Γ m)

theorem Job.keep_yes (z : Job) (l : List z.H) (i : Fin l.length) (h : z.fresh l i) :
    z.keep l i = [l.get i] := by
  unfold Job.keep Refine.Cosets.keep
  exact ite_eq_left h

theorem Job.keep_no (z : Job) (l : List z.H) (i : Fin l.length) (h : ¬z.fresh l i) :
    z.keep l i = [] := by
  unfold Job.keep Refine.Cosets.keep
  exact ite_eq_right h

theorem pruned (h : Data Γ z) (hl : Columns Γ z l) :
    Columns Γ z (fun a => (z a).prune (l a)) := by
  let m := fun a => (l a).length
  let Δ := Γ.bindFin m
  let c := fun a g => (Packet.columnCodec (z a).s (z a).n).put ((z a).col g)
  have f := fresh_bits h hl
  have len : Num Δ (fun b => ((z b.1).keep (l b.1) b.2).length) := by
    apply f.congr
    intro b
    by_cases e : (z b.1).fresh (l b.1) b.2
    · rw [bit_true e, Job.keep_yes _ _ _ e]
      rfl
    · rw [bit_false e, Job.keep_no _ _ _ e]
      rfl
  have body : Word Δ (fun b => ((z b.1).keep (l b.1) b.2).flatMap (c b.1)) := by
    apply (Word.iteEq f (Num.const Δ 1) (entries h hl).word (Word.const Δ [])).congr
    intro b
    by_cases e : (z b.1).fresh (l b.1) b.2
    · rw [ite_eq_left (bit_true e), Job.keep_yes _ _ _ e,
        List.flatMap_singleton]
    · rw [ite_eq_right (mt (bit_eq _).mp e), Job.keep_no _ _ _ e]
      rfl
  have n := count hl
  have size := Num.sumFin n (f := fun a i => ((z a).keep (l a) i).length) len
  have data := Word.tabulateFin n (f := fun a i => ((z a).keep (l a) i).flatMap (c a)) body
  apply (size.put.append data).congr
  intro a
  change _ = Codec.nat.put (((z a).prune (l a)).map (z a).col).length ++
    (((z a).prune (l a)).map (z a).col).flatMap (Packet.columnCodec (z a).s (z a).n).put
  rw [List.length_map, List.flatMap_map, Job.prune_eq, List.length_flatten,
    List.map_ofFn, Fin.sum_ofFn, Scan.flatten_bits, List.map_ofFn]
  rfl

end GI.RAM.First.Affine.Transversal
