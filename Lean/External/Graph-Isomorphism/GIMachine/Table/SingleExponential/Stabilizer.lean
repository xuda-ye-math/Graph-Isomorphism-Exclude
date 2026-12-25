module

public import GIReduce.Table.SingleExponential.Complement
public import GIMachine.First.Atom.Pointwise.Domain
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# Pointwise stabilizers for arbitrary visible letter sets

The auxiliary domain is numbered after the faithful domain. Select
just the requested auxiliary points for the prefix of the stabilizer
chain and then retain the entire faithful domain as the tail.
-/

namespace GI.RAM.First.Atom.Pointwise

open Formula Image GI.SingleExponential

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    (v : α → View) (s : ∀ a, List (v a).G)
    (π : ∀ a, (v a).G →* alternatingGroup (Fin (n a))) (B : ∀ a, Finset (Fin (n a)))
    (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ n)
    (hb : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ k : ∀ b, Fin (n (e b)), Num Δ (fun b => (k b).val) →
        Num Δ (fun b => bit (k b ∈ B (e b))))

include hn hm hb

private theorem marked_numbers :
    Word Γ (fun a => Codec.nat.list.put
      (((List.finRange (n a)).filter fun y => decide (y ∈ B a)).map fun y => (v a).n + y.val)) := by
  let l := fun a => List.finRange (n a)
  let k := fun a => (l a).length
  let j := fun z : Σ a, Fin (k a) => (l z.1).get z.2
  have hk : Num Γ k := hm.congr fun _ => List.length_finRange.symm
  have hj : Num (Γ.bindFin k) (fun z => (j z).val) :=
    (Num.finIndex Γ k).congr fun z => by simp only [j,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have hv := hb (Δ := Γ.bindFin k) Sigma.fst ⟨some,fun _ _ => rfl⟩ j hj
  have hp := select (l := l) (fun a y => decide (y ∈ B a))
    (fun a y => Codec.nat.put ((v a).n + y.val)) hk
    (hv.congr fun z => by
      unfold j
      by_cases h : (l z.1).get z.2 ∈ B z.1
      · rw [bit_true h,ite_eq_left (decide_eq_true h)]
      rw [bit_false h,ite_eq_right (fun he => h (of_decide_eq_true he))])
    (((hn.liftFin k).add hj).put)
  apply hp.congr
  intro a
  change _ = Codec.nat.put (List.map _ _).length ++ (List.map _ _).flatMap Codec.nat.put
  rw [List.length_map,List.flatMap_map]

theorem fixed_words
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (ht : PermList Γ (fun a => (s a).map (fun g => (π a g).val))) :
    PermList Γ (fun a => (fixedLetters (v a).D (s a) (π a) (B a)).map (v a).act) := by
  let σ := fun a => RightAction.ofPerm ((alternatingGroup (Fin (n a))).subtype.comp (π a))
  let e := fun a => Equiv.refl (Fin (n a))
  let w := fun a => joined (v a) (σ a) (e a)
  let u := fun a => ⇑(v a).act
  let z := fun a => ⇑(w a).act
  let t := fun a (g : (v a).G) => (π a g).val
  let l := fun a => (List.finRange (n a)).filter fun y => decide (y ∈ B a)
  have hr (a) (g : (v a).G) (i : Fin (n a)) :
      z a g (Fin.natAdd (v a).n i) = Fin.natAdd (v a).n (t a g i) := by
    rw [show z a g = _ from rfl,right_action]
    simp only [σ,RightAction.toPerm_ofPerm]
    rfl
  have hz := join_list (m := n) s u z t hn hm hs ht
    (fun a => left_action (v a) (σ a) (e a)) hr
  have points : Word Γ (fun a => Codec.nat.list.put (((l a).map Sum.inr).map fun y =>
      ((w a).e y).val)) := by
    apply (marked_numbers v B hn hm hb).congr
    intro a
    rw [List.map_map]
    exact congrArg Codec.nat.list.put (List.map_congr_left fun y _ =>
      (congrArg Fin.val (number_right (v a) (σ a) (e a) y)).symm)
  have h := fastPointwise w s (fun a => (l a).map Sum.inr)
    (fun a => (v a).D.points.map Sum.inl) (hn.add hm) hz points (original_points v σ e hn)
  exact left_list (m := n) (fun a => fixedLetters (v a).D (s a) (π a) (B a))
    u z hn hm h (fun a => left_action (v a) (σ a) (e a))

end GI.RAM.First.Atom.Pointwise
