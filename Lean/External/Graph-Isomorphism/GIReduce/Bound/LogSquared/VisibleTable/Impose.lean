module

public import GIReduce.Bound.LogSquared.Series.Primitive
public import GIReduce.Bound.LogSquared.VisibleTable.Direct

@[expose] public section

/-!
# Intersection of a list whose entries are stable under the kernel
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VisibleTable
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal GI.LogSquared.Wide.TerminalEntry
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L} {T : Hint d R μ} (D : Scope R H)
    (h : Gateway T F c w u N) (fee : ℕ) (f : Inputs F c w u)
open Series
variable (hi : μ.ker ≤ D.embed.range)

def impose : List (Answer H) → Dialogue F c w u (Answer H)
  | [] => .charge fee (.done (Orbit.start D.base))
  | x :: xs => (impose xs).bind (meet D h fee hi x)

theorem impose_trace (l : List (Answer H)) :
    let Q := impose D h fee hi l
    Q.localCost f = (l.length+1)*fee ∧ (Q.requests f).length ≤ l.length ∧
      Compact s (Q.run f) ∧ ((∀ a ∈ l, Stable (μ.comp D.embed).ker (GeneratorCoset.interpret a).solutions) →
        Checks f Q → Exact (Q.run f) (Listed.all l)) := by
  induction l with
  | nil =>
    simp only [impose,Query.localCost,Query.requests,Query.run,List.length_nil,Nat.zero_add,
      Nat.one_mul,add_zero,le_refl,true_and]
    refine ⟨shrink_compact D.base (some (Tables.Input.whole D.base)),fun _ _ => ?_⟩
    ext g
    exact iff_of_true (Orbit.start_exact D.base g) (fun _ h => False.elim (List.not_mem_nil h))
  | cons a l ih =>
    have ht := meet_trace D h fee f hi a ((impose D h fee hi l).run f)
    dsimp only [impose]
    rw [Query.localCost_bind,Query.requests_bind,List.length_append,Query.run_bind,
      List.length_cons,ih.1,ht.1,check_bind]
    refine ⟨(Nat.succ_mul _ _).symm,Nat.add_le_add ih.2.1 ht.2.1,ht.2.2.1,fun hv ok => ?_⟩
    rw [List.forall_mem_cons] at hv
    have he := ih.2.2.2 hv.2 ok.1
    have hb := stable_all _ hv.2
    rw [← show _ = _ from he] at hb
    refine (ht.2.2.2 hv.1 hb ok.2).trans ?_
    rw [show _ = _ from he]
    ext g
    simp only [Listed.all,Set.mem_ofPred_eq,List.forall_mem_cons,Set.mem_inter_iff]

end GI.LogSquared.Wide.VisibleTable
end
