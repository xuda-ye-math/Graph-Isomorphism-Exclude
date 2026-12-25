module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Compare

@[expose] public section

/-!
# Cost of comparison with typed mixed callbacks

The callback sum includes terminal fees in the local part and
the actual child costs as a separate additive term.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

variable {b : Bool} (s : F.Stage b) (w : GeneratorCoset (u.cover.group × u.cover.group))
    {m n : ℕ}

namespace Comparison

variable {s w go} (P : Comparison s w R c m n)
    (L : ∀ q : s.Ticket w, Request go s w work calls q)
    (fee : ℕ) (f : R.ShortAnswers c)


theorem local_cost :
    (P.program L fee).localCost f ≤ 4*fee + P.body.localCost f +
      ((P.log L fee f).map (fun q => (L q).body.localCost f)).sum := by
  simp only [program,Query.localCost,Query.localCost_bind,Query.localCost_substitute,Nat.add_zero]
  have h := ((s.left w).restore_price (s.right w) fee (P.body.run f)
    (fun q => (L q).body.run f)).1
  change (P.attempt fee f).localCost (fun q => (L q).body.run f) ≤ _ at h
  change fee + (P.body.localCost f + (((P.attempt fee f).localCost
    (fun q => (L q).body.run f) + ((P.log L fee f).map
      (fun q => (L q).body.localCost f)).sum) + fee)) ≤ _
  omega

theorem program_work :
    (P.program L fee).localCost f ≤ 4*fee + m + 2*work +
      ((P.visits L fee f).map (fun z => (go z).localCost f)).sum := by
  apply (P.local_cost L fee f).trans
  rw [Nat.add_assoc _ (2*work)]
  exact Nat.add_le_add (Nat.add_le_add_left (P.work f) _)
    ((Route.price_flat _ _ _ _ (fun q => (L q).localCost f True.intro)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (P.length L fee f)) _))

theorem program_calls :
    ((P.program L fee).requests f).length ≤ n + 2*calls +
      ((P.visits L fee f).map (fun z => ((go z).requests f).length)).sum := by
  rw [P.requests,List.length_append,List.length_flatMap,Nat.add_assoc n]
  exact Nat.add_le_add (P.calls f)
    ((Route.price_flat _ _ _ _ (fun q => (L q).requests f True.intro)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (P.length L fee f)) _))

end Comparison

end Raised

end GI.Faithful.Ordinary.Frame
