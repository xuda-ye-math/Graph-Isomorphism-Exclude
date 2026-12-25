module

public import Isomorphism.First.Alternative.Window
public import Isomorphism.First.Alternative.Direct.Entry
public import Isomorphism.First.Alternative.Direct.Intervals

@[expose] public section

/-!
# Removing the small branches from local stack obligations

For large nodes only, supply one entry block and one resume block
with a bound for a single dialogue. The driver adds the threshold
test at the initial interval. Every small node is discharged by the
verified window program with the actual direct fee.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative.Direct

open GI.RAM GI.RAM.Driver GI.Faithful.Window

structure Large (k : ℕ) (D : Drivers) where
  body : Code
  A : ℕ
  b : ℕ
  intervals : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d),
    1 < x.degree → (Scales.mk d).P < x.degree + 2 →
    ∀ f : ∀ y : (Faithful.layout d).Child x, y.val.Reply,
      (∀ y : (Faithful.layout d).Child x, y.val.Good (f y)) →
      ∃ n, Intervals registers body ((inner k).prepared d) (wire d) x f ((D d hd).step x)
          (.start x.payload.encode) n ∧
        n ≤ A * (x.degree + 2 + d + ((D d hd).step x).localCost f)^b

theorem payment (n d v A C b m : ℕ)
    (h : m ≤ A * (n+2+d+v)^b ∨ m ≤ C * v^120 + 6) :
    200*(n+2+d)^2 + m ≤ (206 + A + C) * (n+2+d+v)^(max 120 b) := by
  let N := n+2+d+v
  have hn : 0 < N := by unfold N; omega
  have hu : 1 ≤ N^(max 120 b) := Nat.one_le_pow _ _ hn
  have h₂ : (n+2+d)^2 ≤ N^(max 120 b) :=
    (Nat.pow_le_pow_left (Nat.le_add_right _ v) 2).trans (Nat.pow_le_pow_right hn (by omega))
  have ha := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hn (le_max_right 120 b))
  have hc := Nat.mul_le_mul_left C ((Nat.pow_le_pow_left (Nat.le_add_left v (n+2+d)) 120).trans
    (Nat.pow_le_pow_right hn (le_max_left 120 b)))
  rw [Nat.add_mul, Nat.add_mul]
  unfold N at hu h₂ ha hc
  omega

variable {k d : ℕ} (M : Strategy) (e : ℕ) (K : Large k (drivers M e)) (hd : 5 ≤ d)
    (x : Faithful.Input d) (f : ∀ y : (Faithful.layout d).Child x, y.val.Reply)

theorem small_intervals (hs : x.degree + 2 ≤ (Scales.mk d).P) :
    let q := (drivers M e d hd).step x
    ∃ m, Intervals registers (dispatch k K.body) ((inner k).prepared d) (wire d) x f q
        (.start x.payload.encode) m ∧
      m ≤ (206 + K.A + RAM.Window.directFactor (3+k)) *
        (x.degree + 2 + d + q.localCost f)^(max 120 K.b) := by
  dsimp only [drivers]
  rw [Actual.step_small _ _ _ _ (.inr hs)]
  let r := Faithful.Window.apply Bridge.algorithm e x
  let C := RAM.Window.directFactor (3+k)
  let t := 1 + C*r.2^120 + 1
  refine ⟨4 + (200*(x.degree+2+d)^2 + t), ?_, ?_⟩
  · refine .charge _ (.done (n := 200*(x.degree+2+d)^2 + t) ?_)
    intro s h _ tail
    apply enter x s h tail K.body
    rw [ite_eq_left hs]
    exact finish_run x s h tail e
  · simp only [Query.localCost, Nat.add_zero]
    rw [show 4+(200*(x.degree+2+d)^2 + t) = 200*(x.degree+2+d)^2 + (t+4) by omega]
    exact payment _ _ r.2 K.A C K.b (t+4) (.inr (by unfold t; omega))

theorem intervals : Local registers (dispatch k K.body) ((inner k).prepared d) (wire d)
    (fun x => x.Good) (drivers M e d hd)
    (206 + K.A + RAM.Window.directFactor (3+k)) (max 120 K.b) := by
  intro y g hg
  by_cases h : y.degree + 2 ≤ (Scales.mk d).P
  · exact small_intervals M e K hd y g h
  have ht : d+2 ≤ (Scales.mk d).P := (Scales.mk d).degree_le_P
  have hl : 1 < y.degree := by omega
  obtain ⟨n, hn, hb⟩ := K.intervals d hd y hl (Nat.lt_of_not_ge h) g hg
  refine ⟨200*(y.degree+2+d)^2 + n, hn.prepend (B' := dispatch k K.body) rfl _ ?_, ?_⟩
  · intro s hs _ tail t m run
    apply enter y s hs tail K.body
    rw [ite_eq_right h]
    exact run
  · exact payment _ _ _ _ _ _ _ (.inl hb)

def stack : Stack (inner k) (drivers M e) where
  registers := registers
  slot := rfl
  body := dispatch k K.body
  mode _ _ hs := hs.1.1
  A := 206 + K.A + RAM.Window.directFactor (3+k)
  k := max 120 K.b
  intervals _ hd := intervals M e K hd

end GI.Graph.FirstPlans.Alternative.Direct
