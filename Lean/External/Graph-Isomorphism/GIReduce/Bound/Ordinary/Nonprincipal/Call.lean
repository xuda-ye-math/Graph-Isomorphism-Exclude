module

public import GIReduce.Bound.Ordinary.Nonprincipal.Permit
public import GIReduce.Bound.Ordinary.Linked.Answer

@[expose] public section

/-!
# Running the single top table

If the sampled checks fail, no request is issued. Correct local
entries pass those checks. In either branch the generator list
passed on for synchronization is clipped to the top degree squared.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

variable (he : F.Exact) {c : Rules} {r : Rates}
    (H : Matching.Support c r Available.extent j) (T : Tables.Reduction r d)
    (u : q.OrbitGrid F w) (f : ∀ v : F.Request c, v.val.Reply)

def orbitTableCall : Query (fun v : F.Request c => v.val.Reply) (Tables.Answer (q.top F).range) :=
  if h : q.orbitValid F w he u = true then
    (Ordinary.Table.run T (q.orbit_limits F w hn he u h H)).bind fun b =>
      .done (Linked.Input.clip F.degree b)
  else .done none

theorem orbitTableCall_short : Compact F.degree ((q.orbitTableCall F w hn he H T u).run f) := by
  unfold orbitTableCall
  split
  · rw [Query.run_bind,Query.run]
    intro z hz
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [List.length_take]
    exact min_le_left _ _
  rw [Query.run]
  exact fun _ h => nomatch h

theorem orbitTableCall_exact (ht : T.Correct) (hp : T.Priced) (hu : (q.orbitRows F w).Exact u)
    (hf : ∀ v ∈ (q.orbitTableCall F w hn he H T u).requests f, v.val.Good (f v)) :
    answers ((q.orbitTableCall F w hn he H T u).run f) =
      Matches (q.orbitRows F w).action (q.orbitRows F w).projected := by
  have hv := q.orbitValid_of_exact F w he u hu
  simp only [orbitTableCall,dite_eq_left hv,Query.requests_bind,Query.requests,List.append_nil] at hf
  have hg := Ordinary.Table.correct T (q.orbit_limits F w hn he u hv H) f ht hp hf
  rw [orbitTableCall,dite_eq_left hv,Query.run_bind,Query.run,Linked.Input.clip_eq _ hg.2]
  exact hg.1.trans (q.orbitChecked_exact F w he u hv hu)

theorem orbitTableCall_priced (hp : T.Priced) :
    (q.orbitTableCall F w hn he H T u).localCost f ≤
      (Available.work r).eval (Scales.mk d).F j.measure ∧
    ((q.orbitTableCall F w hn he H T u).requests f).length ≤
      (Available.calls r).eval (Scales.mk d).P j.measure := by
  unfold orbitTableCall
  split
  · rename_i h
    simp only [Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests_bind,
      Query.requests,List.append_nil]
    obtain ⟨h₁,h₂,_⟩ := Ordinary.Table.priced T (q.orbit_limits F w hn he u h H) f hd hp
    have hm := q.orbit_measure F w hn he u h
    rw [Available.work,Available.calls,Monomial.substitute_eval,Monomial.substitute_eval]
    exact ⟨h₁.trans (Monomial.mono_size _ _ (hm.trans ((Matching.packet Available.extent).work_eval
      (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))),
      h₂.trans (Monomial.mono_size _ _ hm)⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

end GI.Faithful.Ordinary.Elementary.Task
