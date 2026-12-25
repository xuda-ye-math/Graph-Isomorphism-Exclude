module

public import GIReduce.Abelian.Types.After
public import GIReduce.Abelian.Types.Full

@[expose] public section

/-!
# Conditions on the actual preliminary request

Only successful local computations and the top table need be trusted
to prove that the request is normalized and its right side is a full
preimage. The preliminary service itself need not be correct for this
conclusion.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

namespace Ticket

variable {N s}

def Full (r : Request C.map.range) : Prop :=
  let _ := labelType N s hs hn
  r.Full (chartDenote (D.denote N.action) C.map C.kernel)

def Ready (r : Request C.map.range) : Prop :=
  Direct hs hn D C r ∧ Full hs hn D C r

end Ticket

def Before (f : Replies N s D C) {X : Type} (q : Program N s D C X) : Prop :=
  ∀ i ∈ q.requests f, (∀ r, i ≠ .preliminary r) → Ticket.Good hs hn i (f i)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q)
    (x y : N.V) (f : Replies N s D C)
    (W : Grid N s) (t : Tables.Answer Q) (b : Tables.Answer (listGroup s))

theorem submit_ready (hW : Projection.Recovery.Exact N.action W x y)
    (ht : answers t = D.top N.action '' D.seek N.action x y)
    (v : Request C.map.range)
    (hv : v ∈ (submit N s hs hn D C R W t b).requests (preliminaryService N s D C f)) :
    Ticket.Ready hs hn D C v := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  refine ⟨submit_direct N s hs hn D C R x y f W t b hW ht v hv,?_⟩
  exact (recovery N s D R.action R.injective).issue_full N.action W x y
    (roster N s hs hn) (roster_full N s hs hn) t C N.gens N.generated
    (asMembers (listGroup s) s rfl) (asMembers_generated _ _ _) R.action R.injective
    (allRows N s (anchor N s hs hn) (fun _ _ => b) hs hn D) N.domain
    (preliminaryService N s D C f) hW ht v hv

theorem after_ready (hW : Projection.Recovery.Exact N.action W x y)
    (h : Before N s hs hn D C f (after N s hs hn D C R W))
    (v : Request C.map.range)
    (hv : Ticket.preliminary v ∈ (after N s hs hn D C R W).requests f) :
    Ticket.Ready hs hn D C v := by
  by_cases hz : 2 ≤ (roster N s hs hn).length
  · obtain ⟨I,hI,he⟩ := checked_exact N s hs hn x y W D R hW
    simp only [Before,after,ite_eq_left hz,hI,Query.requests] at h hv
    have ht : answers (f (.table I)) = I.solutions :=
      h _ List.mem_cons_self (fun _ e => by contradiction)
    rw [List.mem_cons,List.mem_cons,final_trace] at hv
    rcases hv with h₁ | h₁ | h₁
    · contradiction
    · contradiction
    obtain ⟨r,hr,e⟩ := List.mem_map.mp h₁
    cases e
    exact submit_ready N s hs hn D C R x y f W _ _ hW (ht.trans he) _ hr
  · simp only [after,ite_eq_right hz,Query.requests] at hv
    contradiction

theorem before_collect (h : Before N s hs hn D C f (collect N s hs hn D C x y)) :
    Valid N s hs hn D C f (collect N s hs hn D C x y) := by
  intro i hi
  apply h i hi
  rw [collect_trace] at hi
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hi
  intro r he
  rw [comparison] at he
  contradiction

end GI.Vector.Affine.Frame.Types
