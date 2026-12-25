module

public import Isomorphism.First.Alternative.Candidate.Dialogue

@[expose] public section

/-!
# Compiling the candidate dialogue to actual driver requests

Each accepted proposal produces one raw stack request. Each rejected
proposal consumes its already charged direct fee. The same upper bound
on the initial local charge is reused for every suffix of the dialogue.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Direct GI.Faithful.Window

theorem interval_fee {k N : ℕ} (hN : 0 < N) (e : Entry) (n : ℕ) :
    n + fee k N + 8 ≤ fee k N * (e.ticks+n) := by
  have hu : 8 ≤ fee k N := by
    have h := fee_bound k hN (le_refl N)
    omega
  have ht : 2 ≤ e.ticks := by cases e <;> simp [Entry.ticks]
  have hm := Nat.mul_le_mul_left (fee k N) ht
  have hn := Nat.le_mul_of_pos_left n (by omega : 0 < fee k N)
  rw [Nat.mul_add]
  omega

variable {d k : ℕ} {p : Faithful.Parameters} {B : Code} {x : Faithful.Input d}
    {q : Plan p x} {e first : Entry} {a n N : ℕ} (b : ℕ) (f : Children x)

/-- The possibly empty prefix holds all the direct rejections since
the latest stack request. Its cost appears just once in the result. -/
theorem Dialogue.compile (h : Dialogue k B x (Query.induced (handle b x) f) q e n)
    (hs : 1 < x.degree) (hp : (Scales.mk d).P < x.degree + 2)
    (hx : x.degree+1 ≤ N) (hq : (q.substitute (handle b x)).localCost f ≤ N)
    (pre : Prefix k d B first e a) :
    ∃ m, Raw (buffer k) (resolved k B) ((inner k).prepared d) (wire d) x f
        (q.substitute (handle b x)) first m ∧ m ≤ a + first.ticks + fee k N * n := by
  have hN : 0 < N := by omega
  induction h generalizing a first with
  | @done e z n emit =>
    refine ⟨_, .done (n := a+n+1) (fun s h _ tail => pre.done emit s h tail), ?_⟩
    have := interval_fee (k := k) hN e n
    omega
  | charge w next ih =>
    rw [Query.substitute, Query.localCost] at hq
    obtain ⟨m, run, hm⟩ := ih ((Nat.le_add_left _ _).trans hq) pre
    exact ⟨m, .charge w run, hm⟩
  | @ask e y cont rest n m emit next ih =>
    have hu := interval_fee (k := k) hN e n
    rw [Nat.mul_add _ (e.ticks+n)]
    by_cases ht : y.val.degree^4 ≤ x.degree^3
    · have hr := Faithful.recurse_iff.mpr ⟨hs, hp, ht⟩
      let z : Child x := ⟨y.val, hr⟩
      have hy : y.val.degree+1 ≤ N := by have := Faithful.recursive_lt hr; omega
      have handle_eq : handle b x y = .ask z .done := by
        rw [handle, dite_eq_left hr]
        rfl
      have reply : Query.induced (handle b x) f y = f z := by
        rw [Query.induced, handle_eq]
        rfl
      rw [reply] at ih
      rw [Query.substitute, handle_eq, Query.bind] at hq ⊢
      rw [Query.localCost] at hq
      obtain ⟨j, run, price⟩ := ih hq (Prefix.start _ _ _ _)
      refine ⟨_, .ask (n := a+n+fee k N)
        (fun s h _ tail => pre.admitted_step x y.val rest hx hy ht emit s h tail) run, ?_⟩
      simp only [Entry.ticks] at price
      omega
    · have hr : Faithful.route (Scales.mk d).P x.degree y.val.degree ≠ .recurse :=
        fun h => ht (Faithful.recurse_iff.mp h).2.2
      let r := Faithful.Window.apply Bridge.algorithm b y.val
      have handle_eq : handle b x y = .charge r.2 (.done r.1) := by
        rw [handle, dite_eq_right hr]
      have reply : Query.induced (handle b x) f y = r.1 := by
        rw [Query.induced, handle_eq]
        rfl
      rw [reply] at ih
      rw [Query.substitute, handle_eq, Query.bind, Query.bind] at hq ⊢
      rw [Query.localCost] at hq
      have hv : r.2 ≤ N := (Nat.le_add_right _ _).trans hq
      have prefix' := pre.reject b x y.val rest hx ht hv emit
      obtain ⟨j,run,price⟩ := ih ((Nat.le_add_left _ _).trans hq) prefix'
      exact ⟨j,.charge _ run, by omega⟩

end GI.Graph.FirstPlans.Alternative.Candidate
