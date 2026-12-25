module

public import GIReduce.Abelian.Types.Ordinary.Permit
public import GIReduce.Bound.Ordinary.Linked.Answer

@[expose] public section

/-!
# Discharging the projected table with ordinary short calls

Admit packets by their actual measured size. Every occurrence in
the principal dialogue is within this bound. A possibly malformed
answer is clipped before any subsequent computation.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

variable {c : Rules} {r : Rates} (H : Matching.Support c r Available.extent j)
    (T : Tables.Reduction r d)

variable (I : q.LinearTable F) (f : ∀ z : F.Request c, z.val.Reply)

def linearTable : Query (fun z : F.Request c => z.val.Reply) (Tables.Answer (q.top F).range) :=
  letI : Decidable (q.Permitted F he I) := by unfold Permitted; infer_instance
  if h : q.Permitted F he I then
    (Ordinary.Table.run T (q.table_limits F he I H h)).bind fun y =>
      .done (Linked.Input.clip F.degree y)
  else .done none

theorem linearTable_short :
    Compact F.degree ((q.linearTable F he H T I).run f) := by
  simp only [linearTable]
  split
  · rw [Query.run_bind,Query.run]
    intro z hz
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [List.length_take]
    exact min_le_left _ _
  exact fun _ hz => nomatch hz

theorem linearTable_exact (ht : T.Correct) (hp : T.Priced) (h : q.Permitted F he I)
    (hf : ∀ z ∈ (q.linearTable F he H T I).requests f, z.val.Good (f z)) :
    answers ((q.linearTable F he H T I).run f) = I.solutions := by
  simp only [linearTable,dite_eq_left h,Query.requests_bind,Query.requests,List.append_nil] at hf
  have hg := Ordinary.Table.correct T (q.table_limits F he I H h) f ht hp hf
  simp only [linearTable,dite_eq_left h,Query.run_bind,Query.run,Linked.Input.clip_eq _ hg.2]
  exact hg.1

theorem linearTable_priced (hp : T.Priced) :
    (q.linearTable F he H T I).localCost f ≤ (Available.work r).eval (Scales.mk d).F j.measure ∧
    ((q.linearTable F he H T I).requests f).length ≤ (Available.calls r).eval (Scales.mk d).P j.measure := by
  simp only [linearTable]
  split
  · rename_i h
    simp only [Query.localCost_bind,Query.localCost,Nat.add_zero,Query.requests_bind,
      Query.requests,List.append_nil]
    obtain ⟨h₁,h₂,_⟩ := Ordinary.Table.priced T (q.table_limits F he I H h) f hd hp
    unfold Permitted at h
    rw [Available.work,Available.calls,Monomial.substitute_eval,Monomial.substitute_eval]
    exact ⟨h₁.trans (Monomial.mono_size _ _ (h.trans ((Matching.packet Available.extent).work_eval
      (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))),
      h₂.trans (Monomial.mono_size _ _ h)⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

end GI.Faithful.Ordinary.Elementary.Task
