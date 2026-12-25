module

public import GIReduce.Bound.LogSquared.Series.Meet

@[expose] public section

/-!
# Conjunction inside the scope, including the empty list
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

theorem check_bind {α β : Type} {p : Dialogue F c w u α} {q : α → Dialogue F c w u β} :
    Checks f (p.bind q) ↔ Checks f p ∧ Checks f (q (p.run f)) := by
  simp only [Checks,Query.requests_bind,List.forall_mem_append]

def impose : List (Answer H) → Dialogue F c w u (Answer H)
  | [] => .charge fee (.done (Orbit.start D.base))
  | x :: xs => (impose xs).bind (meet D h fee x)

theorem impose_trace (l : List (Answer H)) :
    let Q := impose D h fee l
    Q.localCost f = (l.length+1)*fee ∧ (Q.requests f).length ≤ l.length ∧
      Compact s (Q.run f) ∧ (Checks f Q → Exact (Q.run f) (Listed.all l)) := by
  induction l with
  | nil =>
    simp only [impose,Query.localCost,Query.requests,Query.run,List.length_nil,Nat.zero_add,
      Nat.one_mul,add_zero,le_refl,true_and]
    refine ⟨shrink_compact D.base (some (Tables.Input.whole D.base)),fun _ => ?_⟩
    ext g
    exact iff_of_true (Orbit.start_exact D.base g) (fun _ h => False.elim (List.not_mem_nil h))
  | cons a l ih =>
    have ht := meet_trace D h fee f a ((impose D h fee l).run f)
    dsimp only [impose]
    rw [Query.localCost_bind,Query.requests_bind,List.length_append,Query.run_bind,
      List.length_cons,ih.1,ht.1,check_bind]
    refine ⟨(Nat.succ_mul _ _).symm,Nat.add_le_add ih.2.1 ht.2.1,ht.2.2.1,fun ok => ?_⟩
    have he := ih.2.2.2 ok.1
    refine (ht.2.2.2 ok.2).trans ?_
    rw [show _ = _ from he]
    ext g
    simp only [Listed.all,Set.mem_ofPred_eq,List.forall_mem_cons,Set.mem_inter_iff]


end GI.LogSquared.Wide.Series
end
