module

public import GIMachine.First.Quartic.Projection.Listed.Merge.Result
public import Isomorphism.First.Quartic.Projection.Listed.Parts
public import Isomorphism.First.Quartic.Projection.Listed.Spread.Split

@[expose] public section

/-!
# Entering a test

A singleton is sent to the comparison program. In the other cases
the formula either returns a compressed coset or starts a scan over
the alternatives obtained from the first half of the active slots.
-/

namespace GI.RAM.QuarticProjection.Listed

open Formula First.Quartic.LabelScheme

namespace Parts

variable {α : Type} {Γ : Context α}
    (M : α → Model) (L : ∀ a, (M a).Leaf) (s : ∀ a, (M a).Stack)
    (n : α → ℕ) (I : ∀ a, (M a).SetOfSlots) (p : ∀ a, (M a).Pair)

theorem enter (D : Data Γ M) (hs : Word Γ (fun a => (M a).stack (s a))) (hn : Num Γ n)
    (hi : Word Γ (fun a => mask (I a))) (hp : Word Γ (fun a => (M a).coset (p a))) :
    Word Γ (fun a => (M a).forward (L a) (.test (n a+1) (I a) (p a),s a)) := by
  let v := fun a => (M a).compact (p a)
  have h := Merge.compact M p D.hn hp
  have c := Spread.card M I hi
  refine branch (bit_eq_num c (Num.const Γ 1)) ?_ ?_
  · intro β e he
    have pos := Spread.single (fun b => M (e b)) (fun b => I (e b)) (hi.reindex e) he
    refine (tag true (frame (hs.reindex e) (pos.put.append (h.reindex e)))).congr ?_
    intro b
    rw [Model.forward,Model.request,dite_eq_left (he b)]
    rfl
  intro β e he
  obtain ⟨_,hb,hB⟩ := D.hc
  have exp := (First.Cap.capped hb D.hq).congr fun a => min_eq_right (hB a)
  have split := Spread.split M I v n D.outer D.hn D.hq exp hi h hn
  have small := Merge.shorten M (fun a => some (v a)) D.hn (tag true h)
  have active := Word.iteEq c (Num.const Γ 0) (tag true small) (tag false (tag true split))
  refine ((tag false (frame active hs)).reindex e).congr ?_
  intro b
  rw [Model.forward,Model.request,dite_eq_right (he b)]
  dsimp only [Function.comp_apply,Model.move,Model.start,Model.encode]
  by_cases hz : (I (e b)).card = 0
  · simp only [hz,ite_true]
    rfl
  simp only [hz,ite_false,he b,dite_false]
  rfl

theorem start (D : Data Γ M) (hs : Word Γ (fun a => (M a).stack (s a)))
    (ht : Word Γ (fun a => (M a).task (.test (n a) (I a) (p a)))) :
    Word Γ (fun a => (M a).forward (L a) (.test (n a) (I a) (p a),s a)) := by
  have raw : Word Γ (fun a => Codec.nat.put (n a) ++
      (Driver.frame (mask (I a)) ++ (M a).coset (p a))) := ht.drop (Num.const Γ 2)
  obtain ⟨hn,rest⟩ := Spread.read _ _ raw
  obtain ⟨hi,hp⟩ := Spread.unframe _ _ rest
  have stop := tag false (frame (tag true (tag true (Merge.compact M p D.hn hp))) hs)
  have next := enter M L s (fun a => n a-1) I p D hs (hn.sub (Num.const Γ 1)) hi hp
  apply (Word.iteEq hn (Num.const _ 0) stop next).congr
  intro a
  cases n a with
  | zero => rfl
  | succ k => rfl


/-- Save the unvisited suffix before entering the left test. -/
theorem next (b : ∀ a, (M a).Batch) (p : ∀ a, (M a).Pair) (l : ∀ a, List (M a).Pair)
    (he : ∀ a, (b a).todo = p a :: l a)
    (hs : Word Γ (fun a => (M a).stack (s a)))
    (hb : Word Γ (fun a => (M a).batch (b a))) :
    Word Γ (fun a => (M a).forward (L a) (.scan (b a),s a)) := by
  obtain ⟨hd,hl,hr,hg,ha⟩ := Spread.batch_read M b hb
  have hw := hg.congr (g := fun a => Driver.frame ((M a).coset (p a)) ++
    (M a).goals (l a)) (fun a => by rw [he]; rfl)
  obtain ⟨hp,ht⟩ := Spread.unframe _ _ hw
  let k := fun a => { b a with todo := l a }
  have saved := push M s true k (Spread.batch_write M k hd hl hr ht ha) hs
  have job := test M _ (fun a => (b a).left) p hd hl hp
  refine (tag false (frame job saved)).congr ?_
  intro a
  rw [Model.forward,Model.request] <;> [skip; simp]
  dsimp only [Model.move]
  rw [he]
  rfl

/-- Merge completed batches, or continue with the next alternative. -/
theorem advance (b : ∀ a, (M a).Batch) (hn : Num Γ (fun a => (M a).n))
    (hs : Word Γ (fun a => (M a).stack (s a)))
    (ht : Word Γ (fun a => (M a).task (.scan (b a)))) :
    Word Γ (fun a => (M a).forward (L a) (.scan (b a),s a)) := by
  have hb : Word Γ (fun a => (M a).batch (b a)) := ht.drop (Num.const Γ 2)
  obtain ⟨_,_,_,hg,ha⟩ := Spread.batch_read M b hb
  refine empty hg ?_ ?_
  · intro β e he
    have h := Merge.merge M (fun a => (b a).answers) hn ha
    refine ((tag false (frame (tag true h) hs)).reindex e).congr ?_
    intro x
    have hl : (b (e x)).todo = [] := by
      specialize he x
      cases h : (b (e x)).todo with
      | nil => rfl
      | cons p l =>
        rw [h,Model.goals_cons,Driver.frame_word] at he
        have ht := congrArg List.length he
        simp only [List.length_append,Codec.nat_length,List.length_nil] at ht
        omega
    rw [Model.forward,Model.request] <;> [skip; simp]
    dsimp only [Model.move]
    rw [hl]
    rfl
  intro β e he
  have nonempty (x : β) : ∃ p l, (b (e x)).todo = p::l := by
    cases h : (b (e x)).todo with
    | cons p l => exact ⟨p,l,rfl⟩
    | nil =>
      exfalso
      apply he x
      rw [h]
      rfl
  choose p l hl using nonempty
  exact next (fun x => M (e x)) (fun x => L (e x)) (fun x => s (e x))
    (fun x => b (e x)) p l hl (hs.reindex e) (hb.reindex e)

end Parts
end GI.RAM.QuarticProjection.Listed
