module

public import GIReduce.Bound.LogSquared.Focused.Route

@[expose] public section

/-!
# Advancing the rooted coset

The screen rules out growth in the list passed to a comparison.
A valid nonempty coset necessarily passes it. Empty answers remain
empty at all subsequent radii.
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

variable (v : Answer (t.S.isotropy i))

def turn : Dialogue F c w u (Answer (t.S.isotropy i)) :=
  .charge fee <|
    match v with
    | none => .done none
    | some z =>
      if h : t.screen A i r z = true then
        (D.run i b r fee z h).bind (fun y => .done (t.update i z y))
      else .done none

theorem turn_short : Tables.Compact m ((D.turn i b r fee v).run f) := by
  simp only [turn,Query.run]
  split
  · exact fun _ h => by contradiction
  split
  · rename_i z h
    rw [Query.run_bind,Query.run]
    exact t.update_short _ _ (D.short i b r fee f z h)
  exact fun _ h => by contradiction

theorem turn_exact (hs : ∀ z, v = some z → z.generators.length ≤ t.width^3)
    (hv : values v = A.rooted t.S i r t.source b)
    (ok : Checks f (D.turn i b r fee v)) :
    values ((D.turn i b r fee v).run f) = A.rooted t.S i (r+1) t.source b := by
  cases v with
  | none =>
    have he := A.next_le t.S i r t.source b
    rw [← hv] at he
    exact Set.Subset.antisymm (Set.empty_subset _) he
  | some z =>
    have h := t.screen_of_exact A i r z hv (hs z rfl)
    simp only [Checks,turn,dite_eq_left h,Query.run,Query.run_bind,Query.requests,
      Query.requests_bind,List.append_nil] at ok ⊢
    exact t.update_exact A i r b z D.bounded hv _ (D.exact i b r fee f z h hv ok)

def stepWork (W fee work : ℕ) := fee+(W^2+1)*(fee+work)
def stepCalls (W calls : ℕ) := (W^2+1)*calls

theorem turn_price :
    let L := D.turn i b r fee v
    L.localCost f ≤ stepWork W fee work ∧ (L.requests f).length ≤ stepCalls W calls := by
  simp only [turn,Query.localCost,Query.requests,stepWork,stepCalls]
  split
  · exact ⟨Nat.add_le_add_left (Nat.zero_le _) _,Nat.zero_le _⟩
  split
  · rename_i z h
    have hp := D.priced i b r fee f z h
    simp only [Query.localCost_bind,Query.localCost,Nat.add_zero,
      Query.requests_bind,Query.requests,List.append_nil]
    exact ⟨Nat.add_le_add_left hp.1 _,hp.2⟩
  exact ⟨Nat.add_le_add_left (Nat.zero_le _) _,Nat.zero_le _⟩

end Route
end GI.LogSquared.Wide.Focused
end
