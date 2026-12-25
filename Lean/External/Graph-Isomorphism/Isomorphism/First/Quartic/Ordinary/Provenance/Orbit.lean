module

public import GIReduce.Bound.Ordinary.Nonprincipal.Route

@[expose] public section

/-!
# Children of a routed orbit trace

Short ordinary calls stay on the outer answer channel. A routed
preliminary call contributes its port exactly when its size test
passes. Hence every observed recursive address satisfies any common
property of the fitted ports.
-/

namespace GI.Faithful.Ordinary.OrbitSolver.Routes

open GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary.Task

universe n i

attribute [local instance] test

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    {B : Branch.{n,i,0}} {x : B.Node} {G : Type} (D : Routes B x G)
    (L : R.Bridge F C c) (go : B.Calls (fun z : R.Request C => z.val.Reply) x)
    (f : R.ShortAnswers C) {α : Type}
    (p : Query (OrbitTicket.Reply (F := F) (c := c) (G := G)) α)
    (I : B.Child x → Prop) (port_ok : ∀ y hy, I (D.port y hy).child)

include port_ok

theorem visited_port (t : OrbitTicket F c G) : ∀ w ∈ D.visits t, I w := by
  cases t with
  | ordinary => exact fun _ h => (List.not_mem_nil h).elim
  | preliminary y =>
    rw [visits]
    split
    · rename_i hy
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact port_ok y hy
    · exact fun _ h => (List.not_mem_nil h).elim

theorem actual_port : ∀ w ∈ D.actual L go f p, I w := by
  intro w hw
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hw
  exact D.visited_port I port_ok t w ht

end GI.Faithful.Ordinary.OrbitSolver.Routes
