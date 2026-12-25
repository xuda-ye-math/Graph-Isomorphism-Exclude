module

public import GIReduce.Abelian.Types.Ready

@[expose] public section

/-!
# Contract for the adaptive principal program

Any service for normalized, fully lifted right cosets suffices.
No contract is needed away from the realized trace.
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

theorem grid_ready (o : Option (Grid N s)) (ho : Collected N s x y o)
    (h : Before N s hs hn D C f (finishGrid N s hs hn D C R o))
    (v : Request C.map.range)
    (hv : Ticket.preliminary v ∈ (finishGrid N s hs hn D C R o).requests f) :
    Ticket.Ready hs hn D C v := by
  cases o with
  | none => exact (List.not_mem_nil hv).elim
  | some M => exact after_ready N s hs hn D C R x y f M ho h v hv

theorem no_preliminary (v : Request C.map.range) :
    Ticket.preliminary v ∉ (collect N s hs hn D C x y).requests f := by
  intro hv
  rw [collect_trace] at hv
  obtain ⟨q,_,e⟩ := List.mem_map.mp hv
  rw [comparison] at e
  contradiction

theorem execute_ready (h : Before N s hs hn D C f (execute N s hs hn D C R x y))
    (v : Request C.map.range)
    (hv : Ticket.preliminary v ∈ (execute N s hs hn D C R x y).requests f) :
    Ticket.Ready hs hn D C v := by
  rw [Before,execute,Query.requests_bind] at h
  rw [execute,Query.requests_bind,List.mem_append] at hv
  have hc := before_collect N s hs hn D C x y f
    (fun _ hi => h _ (List.mem_append_left _ hi))
  have he := collect_exact N s hs hn D C x y f hc
  exact grid_ready N s hs hn D C R x y f ((collect N s hs hn D C x y).run f) he
    (fun _ hi => h _ (List.mem_append_right _ hi)) v
    (hv.resolve_left (no_preliminary N s hs hn D C x y f v))

theorem execute_correct (h : Before N s hs hn D C f (execute N s hs hn D C R x y))
    (hr : ∀ v, Ticket.preliminary v ∈ (execute N s hs hn D C R x y).requests f →
      Ticket.Ready hs hn D C v → Ticket.Answered hs hn D C v (f (.preliminary v))) :
    answers ((execute N s hs hn D C R x y).run f) = {g | N.action.act g x = y} := by
  apply execute_exact
  intro i hi
  by_cases hx : ∃ v, i = .preliminary v
  · obtain ⟨v,rfl⟩ := hx
    exact fun _ => hr v hi (execute_ready N s hs hn D C R x y f h v hi)
  exact h i hi (not_exists.mp hx)

end GI.Vector.Affine.Frame.Types
