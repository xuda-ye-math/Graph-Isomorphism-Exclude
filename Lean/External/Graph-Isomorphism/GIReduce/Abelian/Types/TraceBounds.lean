module

public import GIReduce.Abelian.Types.TicketBounds
public import GIReduce.Abelian.Types.Principal

@[expose] public section

/-!
# Bounds on every principal question

Every top input and both lists of every normalized input have explicit
bounds, on arbitrary reply traces with the top replies clipped.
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
    (x y : N.V) (f : Replies N s D C) (W : Grid N s)

def Fits (m : ℕ) : Ticket N s D C → Prop
  | .compare _ _ _ | .probe _ => True
  | .table I => TopShort N s hs hn I
  | .preliminary v => ListsFit N s hs hn D C m v

variable (ht : TopCompact N s D C f m)

include ht in
theorem after_fits (hw : GridShort N s W)
    (i : Ticket N s D C) (hi : i ∈ (after N s hs hn D C R W).requests f) :
    Fits N s hs hn D C m i := by
  simp only [after] at hi
  split at hi
  · split at hi
    · contradiction
    next I hI =>
      rw [Query.requests,Query.requests,List.mem_cons,List.mem_cons,final_trace] at hi
      rcases hi with rfl | rfl | hi
      · exact checked_short N s hs hn D R W hw I hI
      · trivial
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      exact submit_bounds N s hs hn D C R f W hw _ _ (ht I) v hv
  · contradiction

theorem collect_short (hw : (collect N s hs hn D C x y).run f = some W) :
    GridShort N s W := by
  rw [collect_run] at hw
  exact gathered_short N s hs hn _ x y hw

include ht in
theorem grid_fits (o : Option (Grid N s))
    (ho : ∀ M, o = some M → GridShort N s M)
    (i : Ticket N s D C) (hi : i ∈ (finishGrid N s hs hn D C R o).requests f) :
    Fits N s hs hn D C m i := by
  cases o with
  | none => exact (List.not_mem_nil hi).elim
  | some W => exact after_fits N s hs hn D C R f W ht (ho W rfl) i hi

include ht in
theorem principal_fits (i : Ticket N s D C)
    (hi : i ∈ (principal N s hs hn D C R x y).requests f) :
    Fits N s hs hn D C m i := by
  rw [principal_trace,execute,Query.requests_bind,List.mem_append] at hi
  rcases hi with hi | hi
  · rw [collect_trace] at hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    trivial
  · exact grid_fits N s hs hn D C R f ht ((collect N s hs hn D C x y).run f)
      (collect_short N s hs hn D C x y f) i hi

end GI.Vector.Affine.Frame.Types
