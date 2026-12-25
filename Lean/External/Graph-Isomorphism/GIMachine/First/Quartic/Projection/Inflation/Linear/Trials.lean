module

public import GIMachine.First.Quartic.Projection.Inflation.Linear.Replay
public import GIMachine.First.Quartic.Projection.Listed.Safe

@[expose] public section

/-!
# Safe execution of all left and right trials

A traversal must agree on the ordered reply, must call the singleton
operation only in its domain, and must obey the exponential visit bound.
The left answer governs the second call even in the failure case.
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Position GI.Position.Equalizer

variable (M : Listed.Model) (L : M.Leaf) (P : M.Accept)

def Realizes (I : M.SetOfSlots) (a : M.Pair) (y : Option M.Pair) :=
  ∀ n, I.card ≤ n → (M.call L n I a).answer = y ∧
    M.Safe L P n I a ∧ (M.call L n I a).visits ≤ 2^(6*I.card)

variable {M L P} {n : ℕ} {I J : M.SetOfSlots}

theorem trial_facts (hl : J.card ≤ n) (hr : (I \ J).card ≤ n)
    {a : M.Pair} {y : Option M.Pair} (h : Trial (Realizes M L P) J (I \ J) a y) :
    (trial (M.call L n) I J a).answer = y ∧
      M.Safe L P n J a ∧ (∀ b, (M.call L n J a).answer = some b → M.Safe L P n (I \ J) b) ∧
      (trial (M.call L n) I J a).visits ≤ 2^(6*J.card)+2^(6*(I \ J).card) := by
  rcases h with ⟨h,rfl⟩|⟨b,h,k⟩
  · obtain ⟨he,hs,hc⟩ := h n hl
    simp only [trial,thenSolve,he]
    exact ⟨trivial,hs,fun _ z => (nomatch z),hc.trans (Nat.le_add_right _ _)⟩
  · obtain ⟨he,hs,hc⟩ := h n hl
    obtain ⟨he',hs',hc'⟩ := k n hr
    simp only [trial,thenSolve,he]
    exact ⟨he',hs,fun _ z => Option.some.inj z ▸ hs',Nat.add_le_add hc hc'⟩

theorem trials_facts (hl : J.card ≤ n) (hr : (I \ J).card ≤ n)
    {xs : List M.Pair} {ys : List (Option M.Pair)}
    (h : List.Forall₂ (Trial (Realizes M L P) J (I \ J)) xs ys) :
    (xs.map (trial (M.call L n) I J)).map Report.answer = ys ∧
      (∀ a ∈ xs, M.Safe L P n J a ∧
        ∀ b, (M.call L n J a).answer = some b → M.Safe L P n (I \ J) b) ∧
      (∀ r ∈ xs.map (trial (M.call L n) I J),
        r.visits ≤ 2^(6*J.card)+2^(6*(I \ J).card)) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨he,hs,hr',hc⟩ := trial_facts hl hr h
    refine ⟨by rw [List.map_cons,List.map_cons,he,ih.1],?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨hs,hr'⟩
      · exact ih.2.1 _ ha
    · intro r hr'
      rcases List.mem_cons.mp hr' with rfl|hr'
      · exact hc
      · exact ih.2.2 _ hr'

theorem fork {a : M.Pair} {ys : List (Option M.Pair)}
    (hi : 2 ≤ I.card) (len : (M.spread (M.half I) (M.compact a)).length ≤ 2^I.card)
    (hs : List.Forall₂ (Trial (Realizes M L P) (M.half I) (I \ M.half I))
      (M.spread (M.half I) (M.compact a)) ys) :
    Realizes M L P I a (M.merge ys) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    let J := M.half I
    have hj : J ⊆ I := (Faithful.Positions.numbers M.q).first_subset _ _
    have hj' : J.card = I.card / 2 := (Faithful.Positions.numbers M.q).first_card _ (by omega)
    have hk := Finset.card_sdiff_of_subset hj
    obtain ⟨he,hs',hc⟩ := trials_facts (n := n) (I := I) (J := J) (by omega) (by omega) hs
    have h₀ : I.card ≠ 0 := by omega
    have h₁ : I.card ≠ 1 := by omega
    simp only [Listed.Model.Safe,Listed.Model.call,customCompute,customStep,
      ite_eq_right h₀,dite_eq_right h₁]
    let rs := (M.spread J (M.compact a)).map (trial (M.call L n) I J)
    refine ⟨?_,hs',?_⟩
    · change M.merge (rs.map Report.answer) = _
      exact congrArg M.merge he
    · refine (collect_visits rs hc).trans ?_
      rw [show rs.length = (M.spread J (M.compact a)).length from List.length_map _]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _).trans (halves_time hi hj' hk)

end GI.RAM.QuarticProjection.Inflation.Linear
