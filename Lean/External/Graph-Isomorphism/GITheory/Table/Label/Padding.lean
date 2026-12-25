module

public import GITheory.Table.Label.Point

@[expose] public section

/-!
# Padding unmarked points

Marked pairs use the old cell. Two unmarked points admit their full
transporter. Mixed pairs are forbidden. As each action is a permutation,
the transporters on the complement add no restriction to a successful
two-sided match.
-/

namespace GI.Tables.Label.Point

variable {H I J : Type} [Group H] {M K : Subgroup H} (p : Point M K)
    (L : Side H I) (R : Side H J) (T : I → J → Set H)

def padded (x y : Fin p.size) : Set H :=
  match p.lookup L x, p.lookup R y with
  | some i, some j => T i j
  | none, none => {g | p.action.act x g = y}
  | _, _ => ∅

theorem compatible (hc : Rectangle T) (hm : Moves L R T M) :
    Compatible p.action (p.padded L R T) where
  moves := by
    intro x y g hg
    unfold padded at hg
    split at hg
    · rename_i i j hi hj
      obtain ⟨hi',hx⟩ := p.found L hi
      obtain ⟨hj',hy⟩ := p.found R hj
      rw [← hx, ← hy]
      exact p.moves L R (hm hi' hj' hg)
    · exact hg
    · exact False.elim hg
  ternary := by
    intro x x' y y' g a b hg ha hb
    unfold padded at hg ha hb ⊢
    revert hg ha hb
    cases p.lookup L x <;> cases p.lookup L x' <;> cases p.lookup R y <;> cases p.lookup R y' <;>
      intro hg ha hb <;> try exact False.elim hg
    all_goals try exact False.elim ha
    all_goals try exact False.elim hb
    · exact p.action.act_ternary hg ha hb
    · exact hc hg ha hb

variable (hl : L.Distinct M) (hl' : L.Common K) (hr : R.Distinct M) (hr' : R.Common K)
    (hm : Moves L R T M)

include hl hl' hr hr' in
theorem recover {g : H} (hg : g ∈ Matches p.action (p.padded L R T)) : g ∈ Match L R T := by
  constructor
  · intro i hi
    have he := hg (p.mark L i)
    rw [padded, p.at_mark L hl hl' hi] at he
    cases h : p.lookup R (p.action.act (p.mark L i) g) with
    | none => rw [h] at he; exact False.elim he
    | some j =>
      rw [h] at he
      exact ⟨j,(p.found R h).1,he⟩
  · intro j hj
    let x := p.action.act (p.mark R j) g⁻¹
    have hx : p.action.act x g = p.mark R j := p.action.inv_act _ _
    have he := hg x
    rw [hx, padded, p.at_mark R hr hr' hj] at he
    cases h : p.lookup L x with
    | none => rw [h] at he; exact False.elim he
    | some i =>
      rw [h] at he
      exact ⟨i,(p.found L h).1,he⟩

include hl hl' hr hr' hm in
theorem exact : Matches p.action (p.padded L R T) = Match L R T := by
  ext g
  refine ⟨p.recover L R T hl hl' hr hr', ?_⟩
  intro hg x
  rw [padded]
  cases h : p.lookup L x with
  | some i =>
    obtain ⟨hi,hx⟩ := p.found L h
    obtain ⟨j,hj,he⟩ := hg.1 i hi
    rw [← hx, p.moves L R (hm hi hj he), p.at_mark R hr hr' hj]
    exact he
  | none =>
    cases e : p.lookup R (p.action.act x g) with
    | none => exact rfl
    | some j =>
      obtain ⟨hj,hx⟩ := p.found R e
      obtain ⟨i,hi,he⟩ := hg.2 j hj
      exact (p.absent L h hi ((p.action.actEquiv g).injective
        ((p.moves L R (hm hi hj he)).trans hx))).elim

end GI.Tables.Label.Point
