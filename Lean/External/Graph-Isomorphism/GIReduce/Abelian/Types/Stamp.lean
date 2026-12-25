module

public import GIReduce.Abelian.Types.LocalCost

@[expose] public section

/-!
# Saving the denominator for the preliminary solver

A preliminary ticket carries exactly the answer of the preceding
kernel probe. This supplies a concrete chart without a second probe.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

abbrev Marked := Ticket N s D C × Tables.Answer (listGroup s)

abbrev MarkedReply (z : Marked N s D C) := z.1.Reply
abbrev MarkedReplies := ∀ z, MarkedReply N s D C z
abbrev MarkedProgram := Query (MarkedReply N s D C)

def stamp (b : Tables.Answer (listGroup s)) (i : Ticket N s D C) : Marked N s D C :=
  (i, if i.new then b else none)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q)
    (x y : N.V) (g : MarkedReplies N s D C)

def memo : Tables.Answer (listGroup s) := g (.probe (anchor N s hs hn),none)

def replay : Replies N s D C := fun t =>
  g (stamp N s D C (memo N s hs hn D C g) t)

def firstMarked : MarkedProgram N s D C (Option (Grid N s)) :=
  Query.reindex (Reply := MarkedReply N s D C) (fun t => (t,none))
    (collect N s hs hn D C x y)

theorem first_run :
    (firstMarked N s hs hn D C x y).run g =
      (collect N s hs hn D C x y).run (replay N s hs hn D C g) := by
  rw [firstMarked,Query.reindex_run,collect_run,collect_run]
  rfl

theorem first_trace :
    (firstMarked N s hs hn D C x y).requests g =
      ((collect N s hs hn D C x y).requests (replay N s hs hn D C g)).map
        (stamp N s D C (memo N s hs hn D C g)) := by
  rw [firstMarked,Query.reindex_requests,collect_trace,collect_trace,List.map_map,List.map_map]
  rfl

def lastMarked : Option (Grid N s) → MarkedProgram N s D C (Tables.Answer N.G)
  | none => .done none
  | some W =>
    let a := anchor N s hs hn
    if 2 ≤ (roster N s hs hn).length then
      match checkedTop N s hs hn W D R with
      | none => .done none
      | some I => .ask (.table I,none) fun t =>
        .ask (.probe a,none) fun b =>
          Query.reindex (Reply := MarkedReply N s D C) (fun v => (.preliminary v,b))
            (submit N s hs hn D C R W t b)
    else .done (W a a)

variable (o : Option (Grid N s))

theorem last_run :
    (lastMarked N s hs hn D C R o).run g =
      (finishGrid N s hs hn D C R o).run (replay N s hs hn D C g) := by
  cases o with
  | none => rfl
  | some W =>
    simp only [lastMarked,finishGrid,after]
    split
    · cases checkedTop N s hs hn W D R
      · rfl
      · simp only [Query.run,finalStage,Query.reindex_run]
        rfl
    · rfl

theorem last_trace :
    (lastMarked N s hs hn D C R o).requests g =
      ((finishGrid N s hs hn D C R o).requests (replay N s hs hn D C g)).map
        (stamp N s D C (memo N s hs hn D C g)) := by
  cases o with
  | none => rfl
  | some W =>
    simp only [lastMarked,finishGrid,after]
    split
    · cases checkedTop N s hs hn W D R
      · rfl
      · simp only [Query.requests,finalStage,Query.reindex_requests,List.map_cons,List.map_map]
        rfl
    · rfl

theorem last_local : (lastMarked N s hs hn D C R o).localCost g = 0 := by
  cases o with
  | none => rfl
  | some W =>
    simp only [lastMarked]
    split
    · cases checkedTop N s hs hn W D R
      · rfl
      · simp only [Query.localCost,Query.reindex_cost,submit,Projection.Recovery.issue,
          ChartAnswer.issue_local]
    · rfl

end GI.Vector.Affine.Frame.Types
