module

public import GIMachine.First.Quartic.Projection.Inflation.Linear.Trials

@[expose] public section

/-!
# Valid singletons and exact output of the listed interpreter

The membership test on the original pair domain and the test used
by the listed interpreter agree on every list. Recompressing a
compressed coset leaves its ordered generator stream unchanged.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Position GI.Position.Equalizer GI.Faithful.Layer

theorem compress_twice {T : Type} (test : List T → T → Bool) (xs : List T) :
    compressWith test (compressWith test xs) = compressWith test xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [compressWith]
    split
    · exact ih
    · rename_i h
      simp only [compressWith,ih,ite_eq_right h]

variable {M : Listed.Model} {L : M.Leaf} {P : M.Accept}
    {G H : Type} [Group G] [Group H] {rate : ℕ}

theorem singleton {i : Fin M.q} {a : M.Pair} (h : P i (M.compact a)) :
    Realizes M L P {i} a (M.shorten (L i (M.compact a))) := by
  intro n hn
  cases n with
  | zero => rw [Finset.card_singleton] at hn; omega
  | succ n =>
    simp only [Listed.Model.Safe,Listed.Model.call,customCompute,customStep,
      Finset.card_singleton,one_ne_zero,ite_false,dite_true]
    exact ⟨rfl,h,Nat.one_le_pow _ _ (by decide)⟩

variable (M) (w : M.S →* Wreath G (Fin M.q)) (f : G →* H)

def valid : M.Accept := fun i a =>
  Site w f i a ∧ 2^a.generators.length ≤ Nat.card (M.S × M.S)

variable {w f} (leaf : AtOne w f rate)

def invoke : M.Leaf := by
  classical
  exact fun i a => if h : valid M w f i a then (leaf i a h.1 h.2).data.answer else none

theorem invoke_eq (i : Fin M.q) (a : M.Pair) (h : valid M w f i a) :
    invoke M leaf i a = (leaf i a h.1 h.2).data.answer := by
  rw [invoke,dite_eq_left h]

private theorem site_one (i : Fin M.q) (a b : M.Pair) (he : M.compact a = b)
    (e : Site w f i b) (hl : 2^b.generators.length ≤ Nat.card (M.S × M.S)) :
    Realizes M (invoke M leaf) (valid M w f) {i} a (M.shorten (leaf i b e hl).data.answer) := by
  subst b
  rw [← invoke_eq M leaf i _ (show valid M w f i (M.compact a) from ⟨e,hl⟩)]
  exact singleton ⟨e,hl⟩

variable (hw : Equalizer.positions w = Equalizer.positions M.w)
  (test : List (M.S × M.S) → M.S × M.S → Bool) (ok : MembershipSpec test)

include hw ok in
theorem rules :
    Rules leaf test (Realizes M (invoke M leaf) (valid M w f)) := by
  have hm := M.member_eq test ok
  constructor
  · intro i a e hl
    have he : M.compact a = compact test (compact test a) := by
      rw [Listed.Model.compact,hm]
      simp only [compact,compress_twice]
    simpa only [Listed.Model.shorten,hm] using site_one M leaf i a _ he e hl
  · intro I a ys hi len hs
    rw [hw,← hm] at len hs
    rw [← hm]
    exact fork hi len hs

include hw ok in
theorem run [Finite M.S] (hq : 0 < M.q) (a : M.Pair) (ha : a.solutions ⊆ matched w f) :
    let L := invoke M leaf
    M.Safe L (valid M w f) M.q Finset.univ a ∧
      (M.custom L a).visits ≤ 2^(6*M.q) ∧
      (compareAll leaf test ok a ha).data.answer = M.shorten (M.custom L a).answer := by
  obtain ⟨z,hz,he⟩ := run_all (rules M leaf hw test ok) ok hq a ha
  have hc : (Finset.univ : M.SetOfSlots).card = M.q := by simp
  obtain ⟨h,hs,hv⟩ := hz M.q hc.le
  rw [hc] at hv
  refine ⟨hs,hv,?_⟩
  rw [he,Listed.Model.shorten,Listed.Model.custom,h,M.member_eq test ok]

end GI.RAM.QuarticProjection.Inflation.Linear
