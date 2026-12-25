module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ports

@[expose] public section

/-!
# Substituting all ordinary and preliminary calls

A preliminary child is visited once for each actual execution of
its question. The work and length inequalities separate the local
charges from those of the recorded recursive executions.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Tasks GI.Abelian.Preliminary GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary.Task

universe n i

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    {B : Branch.{n,i,0}} {x : B.Node} {G : Type}

namespace Routes

variable (D : Routes B x G) (L : R.Bridge F C c)
    (go : B.Calls (fun z : R.Request C => z.val.Reply) x)
    (f : R.ShortAnswers C)

theorem list_cost (l : List (OrbitTicket F c G)) :
    (l.map fun t => (D.send L go t).localCost f).sum =
      ((l.flatMap D.visits).map fun z => (go z).localCost f).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons,List.sum_cons,D.send_cost,ih,List.flatMap_cons,List.map_append,List.sum_append]

theorem list_length (l : List (OrbitTicket F c G)) :
    (l.flatMap fun t => (D.send L go t).requests f).length ≤ l.length +
      ((l.flatMap D.visits).map fun z => ((go z).requests f).length).sum := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.flatMap_cons,
      List.map_append,List.sum_append]
    refine (Nat.add_le_add (D.send_length L go f t) ih).trans_eq ?_
    ac_rfl

theorem list_mass (l : List (OrbitTicket F c G)) :
    ((l.flatMap D.visits).map fun z => B.mass (B.next x z)^4).sum ≤
      ((l.filterMap OrbitTicket.selected).length : ℝ) * (D.mass : ℝ)^4 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append]
    refine (add_le_add (D.visit_mass t) ih).trans_eq ?_
    rw [← add_mul,← Nat.cast_add]
    apply congrArg (fun z : ℕ => (z : ℝ) * (D.mass : ℝ)^4)
    cases t <;> simp [List.filterMap_cons,OrbitTicket.selected,Nat.add_comm]

variable {α : Type} (p : Query (OrbitTicket.Reply (F := F) (c := c) (G := G)) α)

def answer := Query.induced (D.send L go) f

def actual := (p.requests (D.answer L go f)).flatMap D.visits

theorem route_valid (hf : ValidShort f (p.substitute (D.send L go)))
    (hr : ∀ z ∈ D.actual L go f p, ValidShort f (go z) → B.Good (B.next x z) ((go z).run f))
    (t : OrbitTicket F c G) (ht : t ∈ p.requests (D.answer L go f)) (hs : D.allowed t) :
    D.valid t (D.answer L go f t) := by
  refine D.send_valid L go f t hs ?_ ?_
  · unfold ValidShort at hf
    rw [Query.requests_substitute] at hf
    exact fun z hz => hf z (List.mem_flatMap.mpr ⟨t,ht,hz⟩)
  exact fun z hz => hr z (List.mem_flatMap.mpr ⟨t,ht,hz⟩)

theorem route_cost :
    (p.substitute (D.send L go)).localCost f =
      p.localCost (D.answer L go f) + ((D.actual L go f p).map fun z => (go z).localCost f).sum := by
  rw [Query.localCost_substitute,D.list_cost]
  rfl

theorem route_length :
    ((p.substitute (D.send L go)).requests f).length ≤
      (p.requests (D.answer L go f)).length +
        ((D.actual L go f p).map fun z => ((go z).requests f).length).sum := by
  rw [Query.requests_substitute]
  exact D.list_length L go f _

theorem route_mass (hl : ((p.requests (D.answer L go f)).filterMap OrbitTicket.selected).length ≤ 1) :
    ((D.actual L go f p).map fun z => B.mass (B.next x z)^4).sum ≤ (D.mass : ℝ)^4 := by
  refine (D.list_mass (p.requests (D.answer L go f))).trans ?_
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hl)

end Routes
end GI.Faithful.Ordinary.OrbitSolver
