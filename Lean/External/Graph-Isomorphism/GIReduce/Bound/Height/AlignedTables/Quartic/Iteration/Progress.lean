module

public import GIReduce.Bound.Height.Refine.Step

@[expose] public section

/-!
# Strict descent or simultaneous stabilization

An accepted restriction is enlarged to its independent row envelope before
comparing ranks. The envelope cannot escape the previous packet. Equality of
the ranks then implies equality of the envelopes, even if the two original
restrictions differed.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {u : Perm n}

/-- A strict nonempty paired subcoset lowers the computed binary rank. -/
theorem rank_strict [Finite Q] {z v : GeneratorCoset (A.Product B)}
    (hs : v.solutions ⊂ z.solutions) : A.rank B v < A.rank B z := by
  by_contra h
  exact hs.2 (A.rank_reverse B hs.1 h)

namespace Join

variable [Finite G] {Φ : ℝ} (J : A.Join B Φ) (p : A.Packet B u)

theorem bracket {z : GeneratorCoset (A.Product B)}
    (h : J.expanded u ⊆ z.solutions) (hz : z.solutions ⊆ p.value.solutions)
    (ha : z.solutions ⊆ A.equality B u) :
    J.expanded u ⊆ (A.packet B u z ha).value.solutions ∧
      (A.packet B u z ha).value.solutions ⊆ p.value.solutions := by
  rw [A.packet_eq]
  exact ⟨h.trans (A.extensive B u _ ha),(A.envelope_mono B u hz).trans p.full⟩

theorem compare_advances [Finite Q] (h : J.expanded u ⊆ p.value.solutions)
    (a b : GeneratorCoset (A.Product B)) (ha : a.solutions = J.firstSet p.value)
    (hb : b.solutions = J.secondSet p.value)
    (ha' : a.solutions ⊆ A.equality B u) (hb' : b.solutions ⊆ A.equality B u) :
    J.Advances p (p.compare a b ha' hb') := by
  have hl := J.bracket p (z := a) (by rw [ha]; exact fun _ hx => (J.restricted p h hx).1)
    (by rw [ha]; exact fun _ hx => hx.1) ha'
  have hr := J.bracket p (z := b) (by rw [hb]; exact fun _ hx => (J.restricted p h hx).2)
    (by rw [hb]; exact fun _ hx => hx.1) hb'
  simp only [Packet.compare]
  split
  · exact ⟨hl.1,by assumption⟩
  rename_i h₁
  split
  · exact ⟨hr.1,by assumption⟩
  rename_i h₂
  apply J.stable p h a b ha hb
  · rw [← A.packet_eq B u a ha']
    exact A.rank_reverse B hl.2 h₁
  rw [← A.packet_eq B u b hb']
  exact A.rank_reverse B hr.2 h₂

theorem turn_advances [Finite Q] [DecidableEq Q]
    (h : J.expanded u ⊆ p.value.solutions)
    (a b : Answer (A.Product B)) (ha : values a = J.firstSet p.value)
    (hb : values b = J.secondSet p.value) :
    J.Advances p (p.turn a b) := by
  cases a with
  | none =>
    change ∅ = J.firstSet p.value at ha
    exact Set.eq_empty_of_subset_empty (ha.symm ▸
      (show J.expanded u ⊆ J.firstSet p.value from fun _ hx => (J.restricted p h hx).1))
  | some a =>
    cases b with
    | none =>
      change ∅ = J.secondSet p.value at hb
      exact Set.eq_empty_of_subset_empty (hb.symm ▸
        (show J.expanded u ⊆ J.secondSet p.value from fun _ hx => (J.restricted p h hx).2))
    | some b =>
      change a.solutions = _ at ha
      change b.solutions = _ at hb
      have ha' : a.solutions ⊆ A.equality B u := by
        rw [ha]
        exact fun _ hx => p.inside hx.1
      have hb' : b.solutions ⊆ A.equality B u := by
        rw [hb]
        exact fun _ hx => p.inside hx.1
      rw [p.turn_eq a b ha' hb']
      exact J.compare_advances p h a b ha hb ha' hb'

end Join

end GI.Faithful.Linked.Presented.Side
