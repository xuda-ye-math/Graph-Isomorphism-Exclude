module

public import GIReduce.Abelian.Types.Ticket

@[expose] public section

/-!
# The preliminary stage on the principal frame

One homogeneous denominator reply supplies all invisible generators.
The actual normalized question, when present, is sent to the preliminary
service. No correctness assumption is made on other requests.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q)
    (x y : N.V) (f : Replies N s D C)
    (W : Grid N s) (t : Tables.Answer Q) (b : Tables.Answer (listGroup s))

def submit : Query (Request.Reply (H := C.map.range)) (Tables.Answer N.G) := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  exact (recovery N s D R.action R.injective).issue N.action W
    (roster N s hs hn) (roster_full N s hs hn) t C N.gens N.generated
    (asMembers (listGroup s) s rfl) (asMembers_generated _ _ _) R.action R.injective
    (allRows N s (anchor N s hs hn) (fun _ _ => b) hs hn D) N.domain

def finalStage : Program N s D C (Tables.Answer N.G) :=
  Query.reindex (Reply := Ticket.Reply) Ticket.preliminary (submit N s hs hn D C R W t b)

theorem final_trace :
    (finalStage N s hs hn D C R W t b).requests f =
    ((submit N s hs hn D C R W t b).requests (preliminaryService N s D C f)).map
      Ticket.preliminary := by
  rw [finalStage,Query.reindex_requests]
  rfl

theorem submit_count :
    ((submit N s hs hn D C R W t b).requests (preliminaryService N s D C f)).length ≤ 1 := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  exact (recovery N s D R.action R.injective).issue_count N.action W
    (roster N s hs hn) (roster_full N s hs hn) t C N.gens N.generated
    (asMembers (listGroup s) s rfl) (asMembers_generated _ _ _) R.action R.injective
    (allRows N s (anchor N s hs hn) (fun _ _ => b) hs hn D) N.domain
    (preliminaryService N s D C f)

variable (hW : Projection.Recovery.Exact N.action W x y)
    (ht : answers t = D.top N.action '' D.seek N.action x y)

include hW ht in
theorem submit_direct (v : Request C.map.range)
    (hv : v ∈ (submit N s hs hn D C R W t b).requests (preliminaryService N s D C f)) :
    Ticket.Direct hs hn D C v := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  exact (recovery N s D R.action R.injective).issue_normalized N.action W x y
    (roster N s hs hn) (roster_full N s hs hn) t C N.gens N.generated
    (asMembers (listGroup s) s rfl) (asMembers_generated _ _ _) R.action R.injective
    (allRows N s (anchor N s hs hn) (fun _ _ => b) hs hn D) N.domain
    (preliminaryService N s D C f) hW ht v hv

include hW ht in
theorem final_exact (hb : Ticket.Good hs hn
    (Ticket.probe (D := D) (C := C) (anchor N s hs hn)) b)
    (h : Valid N s hs hn D C f (finalStage N s hs hn D C R W t b)) :
    answers ((finalStage N s hs hn D C R W t b).run f) = {g | N.action.act g x = y} := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  rw [finalStage,Query.reindex_run]
  refine (recovery N s D R.action R.injective).issue_exact N.action W x y
    (roster N s hs hn) (roster_full N s hs hn) t C N.gens N.generated
    (asMembers (listGroup s) s rfl) (asMembers_generated _ _ _) R.action R.injective
    (allRows N s (anchor N s hs hn) (fun _ _ => b) hs hn D) N.domain
    (preliminaryService N s D C f) hW ht ?_ ?_
  · exact allRows_eq N s _ (fun _ _ => b) hs hn D
      (valid_of_image _ _ _ _ hb)
  · intro r hr
    apply h (.preliminary r)
    rw [final_trace]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩

end GI.Vector.Affine.Frame.Types
