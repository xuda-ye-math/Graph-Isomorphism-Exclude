module

public import GIReduce.Bound.LogSquared.Focused.Walk

@[expose] public section

/-!
# Prescribing the root image

Translate the shifted answer back in the full cover. Only the row
count enters the number of iterations.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Linked
variable {G Q B : Type} [Group G] [Group Q] {s m n k a l W work calls fee : ℕ}
    {R : Numbered d s G} {t : Linked.Input d m s k n G Q}

open GI.Faithful.Linked.Input
namespace Route
variable {A : Parts t.S.rows (Fin l)}
    (D : Route t A F c w u N a W work calls) [DecidableEq G]
    (i : Fin k) (b : Fin n → Bool) (r : ℕ) (fee : ℕ)
    (f : Inputs F c w u)

variable (v : Fin k)

def shifted (z : G) := fun x => t.target (t.S.points.act x z)

def branch : Dialogue F c w u (Answer G) :=
  .charge fee <|
    match t.transporter i v with
    | none => .done none
    | some z =>
      (D.walk i (shifted (t := t) z.rep) fee k).bind (fun y => .done (t.translate i z.rep y))

theorem branch_short : Tables.Compact m ((D.branch i fee v).run f) := by
  simp only [branch,Query.run]
  split
  · exact fun _ h => by contradiction
  rw [Query.run_bind,Query.run]
  exact t.translate_short _ _ (D.walk_short i _ k fee f (Fin.pos i).ne')

theorem branch_exact (ok : Checks f (D.branch i fee v)) :
    values ((D.branch i fee v).run f) = A.branch t.S i t.source t.target v := by
  simp only [Checks,branch,Query.run,Query.requests] at ok ⊢
  cases hn : t.transporter i v with
  | none =>
    have he := Tables.transporter_exact t.coverNumbered t.S.labels i v
    rw [← transporter,hn] at he
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g h
    exact he.ge h.1
  | some z =>
    rw [hn,Query.requests_bind,Query.requests,List.append_nil] at ok
    have h := D.walk_exact i (shifted (t := t) z.rep) k fee f ok
    ext g
    rw [Query.run_bind,Query.run,values,translate,Matching.Problem.mem_translate,
      projected_solutions,← values,h,A.branch_image _ _ _ _ _ (t.moves i v hn),Fintype.card_fin]
    rfl

theorem branch_price :
    let L := D.branch i fee v
    L.localCost f ≤ fee+(k+1)*stepWork W fee work ∧ (L.requests f).length ≤ k*stepCalls W calls := by
  simp only [branch,Query.localCost,Query.requests]
  split
  · exact ⟨Nat.add_le_add_left (Nat.zero_le _) _,Nat.zero_le _⟩
  rename_i z _
  have hp := D.walk_price i (shifted (t := t) z.rep) k fee f
  simp only [Query.localCost_bind,Query.localCost,Nat.add_zero,
    Query.requests_bind,Query.requests,List.append_nil]
  exact ⟨Nat.add_le_add_left hp.1 _,hp.2⟩

end Route
end GI.LogSquared.Wide.Focused
end
