module

public import Isomorphism.First.Quartic.Large.Dialogue
public import Isomorphism.First.Quartic.Large.Prefix
public import Isomorphism.First.Quartic.Guard.Route

@[expose] public section

/-!
# Compiling the quartic dialogue to stack requests

A proposal passing the power test gives one request in the original
stack layout. A rejected proposal is answered by the Luks machine and
extends the current prefix. Its charge is already part of the local
cost of the substituted plan.
-/

namespace GI.Quartic.Large

open GI.RAM.Driver GI.RAM.QuarticDirect
open GI.Graph.FirstPlans (wire)
open GI.Graph.FirstPlans.Alternative.Direct (inner)
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)

variable {d k : ℕ} {p : Faithful.Parameters} {B : Code} {x : Faithful.Input d}
    {q : Plan p x} {e first : Entry} {a n N : ℕ} (b : ℕ) (hd : 5 ≤ d) (f : Children x)

/-- The budget of the prefix is added once, including when several
rejected proposals precede a single accepted request. -/
theorem Dialogue.compile (h : Dialogue k B x (Query.induced (handle b hd x) f) q e n)
    (hp : requestScale d < x.degree + 2)
    (hx : x.degree+1 ≤ N) (hq : (q.substitute (handle b hd x)).localCost f ≤ N)
    (pre : Prefix k d B first e a) :
    ∃ m, Raw (buffer k) (resolved k B) ((inner k).prepared d) (wire d) x f
        (q.substitute (handle b hd x)) first m ∧ m ≤ a + first.ticks + fee k N * n := by
  have hf : 8 ≤ fee k N := by
    have := fee_bound k (by omega : 0 < N) (le_refl N)
    omega
  induction h generalizing a first with
  | @done e z n emit =>
    refine ⟨_,.done (n := a+n+1) (fun s h _ tail => pre.done emit s h tail),?_⟩
    have := interval_fee hf e n
    omega
  | charge w next ih =>
    rw [Query.substitute,Query.localCost] at hq
    obtain ⟨m,run,hm⟩ := ih ((Nat.le_add_left _ _).trans hq) pre
    exact ⟨m,.charge w run,hm⟩
  | @ask e y cont rest n m emit next ih =>
    have hu := interval_fee hf e n
    rw [Nat.mul_add _ (e.ticks+n)]
    have ht := RAM.QuarticGuard.candidate_iff hd hp y.val.degree
    by_cases htest : y.val.degree^4 ≤ x.degree^3
    · have hr := ht.mp htest
      let z : Child x := ⟨y.val,original_edge hd hr⟩
      have hy : y.val.degree+1 ≤ N := by have := Faithful.recursive_lt hr; omega
      have handle_eq : handle b hd x y = .ask z .done := by
        rw [handle,dite_eq_left hr]
        rfl
      have reply : Query.induced (handle b hd x) f y = f z := by
        rw [Query.induced,handle_eq]
        rfl
      rw [reply] at ih
      rw [Query.substitute,handle_eq,Query.bind] at hq ⊢
      rw [Query.localCost] at hq
      obtain ⟨j,run,price⟩ := ih hq (Prefix.start _ _ _ _)
      refine ⟨_,.ask (n := a+n+fee k N)
        (fun s h _ tail => pre.admitted_step x y.val rest hx hy htest emit s h tail) run,?_⟩
      simp only [Entry.ticks] at price
      omega
    · have hr := mt ht.mpr htest
      let r := Window.solve b y.val
      have handle_eq : handle b hd x y = .charge r.2 (.done r.1) := by
        rw [handle,dite_eq_right hr]
      have reply : Query.induced (handle b hd x) f y = r.1 := by
        rw [Query.induced,handle_eq]
        rfl
      rw [reply] at ih
      rw [Query.substitute,handle_eq,Query.bind,Query.bind] at hq ⊢
      rw [Query.localCost] at hq
      have hv : r.2 ≤ N := (Nat.le_add_right _ _).trans hq
      have prefix' := pre.reject b x y.val rest hx htest hv emit
      obtain ⟨j,run,price⟩ := ih ((Nat.le_add_left _ _).trans hq) prefix'
      exact ⟨j,.charge _ run,by omega⟩

end GI.Quartic.Large
