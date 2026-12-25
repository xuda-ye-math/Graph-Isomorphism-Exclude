module

public import Isomorphism.First.Quartic.Projection.Listed.Tasks
public import Isomorphism.First.Quartic.Projection.Listed.Return

@[expose] public section

/-!
# Dispatching one internal step or one comparison

The forward program produces a tag and the next state or a framed
request. A successful comparison restores the stack and compresses
the answer before any further test is started.
-/

namespace GI.RAM.QuarticProjection.Listed

open Formula

variable {α : Type} {Γ : Context α} (M : α → Model)
    (L : ∀ a, (M a).Leaf) (s : ∀ a, (M a).Stack)

private theorem pending (t : ∀ a, (M a).Task) (V : Data Γ M)
    (hs : Word Γ (fun a => (M a).stack (s a)))
    (ht : Word Γ (fun a => (M a).task (t a)))
    (h : ∀ a, ((M a).task (t a)).headD false = false) :
    Word Γ (fun a => (M a).forward (L a) (t a,s a)) := by
  refine Parts.top (ht.drop (Num.const Γ 1)) ?_ ?_
  · intro β e he
    have scan (x : β) : ∃ b, t (e x) = .scan b := by
      specialize he x
      have bit := h (e x)
      cases ht' : t (e x) <;> rw [ht'] at he bit <;> first | exact ⟨_,rfl⟩ | contradiction
    choose b hb using scan
    have hw : Word (Γ.reindex e) (fun x => (M (e x)).task (.scan (b x))) :=
      (ht.reindex e).congr fun x => congrArg (M (e x)).task (hb x)
    refine (Parts.advance (fun x => M (e x)) (fun x => L (e x)) (fun x => s (e x)) b
      (V.hn.reindex e) (hs.reindex e) hw).congr ?_
    intro x
    rw [hb]
  intro β e he
  have test (x : β) : ∃ n I p, t (e x) = .test n I p := by
    specialize he x
    have bit := h (e x)
    cases ht' : t (e x) <;> rw [ht'] at he bit <;> first | exact ⟨_,_,_,rfl⟩ | contradiction
  choose n I p hp using test
  have hw : Word (Γ.reindex e) (fun x => (M (e x)).task (.test (n x) (I x) (p x))) :=
    (ht.reindex e).congr fun x => congrArg (M (e x)).task (hp x)
  refine (Parts.start (fun x => M (e x)) (fun x => L (e x)) (fun x => s (e x)) n I p
    (V.reindex e) (hs.reindex e) hw).congr ?_
  intro x
  rw [hp]

theorem forward (x : ∀ a, (M a).State) (V : Data Γ M)
    (h : Word Γ (fun a => (M a).encode (x a))) :
    Word Γ (fun a => (M a).forward (L a) (x a)) := by
  obtain ⟨ht,hs⟩ := Parts.read M x h
  refine Parts.top ht ?_ ?_
  · intro β e he
    have value (y : β) : ∃ z, (x (e y)).1 = .value z := by
      specialize he y
      cases h' : (x (e y)).1 <;> rw [h'] at he <;> first | exact ⟨_,rfl⟩ | contradiction
    choose z hz using value
    have hw : Word (Γ.reindex e) (fun y => (M (e y)).task (.value (z y))) :=
      (ht.reindex e).congr fun y => congrArg (M (e y)).task (hz y)
    refine (Parts.ret (fun y => M (e y)) (fun y => L (e y)) (fun y => (x (e y)).2) z
      (hs.reindex e) hw).congr ?_
    intro y
    rw [← hz]
  intro β e he
  exact pending (fun y => M (e y)) (fun y => L (e y)) (fun y => (x (e y)).2)
    (fun y => (x (e y)).1) (V.reindex e) (hs.reindex e) (ht.reindex e) he

theorem resume (z : ∀ a, Option (M a).Pair) (hn : Num Γ (fun a => (M a).n))
    (h : Word Γ (fun a => Driver.frame ((M a).stack (s a)) ++ (M a).answer (z a))) :
    Word Γ (fun a => (M a).encode (.value ((M a).shorten (z a)),s a)) := by
  obtain ⟨hs,hz⟩ := Spread.unframe _ _ h
  exact Parts.frame (Parts.tag true (Merge.shorten M z hn hz)) hs

end GI.RAM.QuarticProjection.Listed
