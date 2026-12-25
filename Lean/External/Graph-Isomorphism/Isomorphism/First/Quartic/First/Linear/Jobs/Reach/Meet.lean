module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Reentry

@[expose] public section

/-!
# Predicates on actual auxiliary visits

A predicate on auxiliary addresses can be propagated together with
the exact frame property on ordinary addresses. It is tested only
on the recorded children. No condition is imposed on unused ports.
-/

namespace GI.Faithful.Ordinary.Frame.Mixed

open GI.Tasks

universe i

variable {d e : ℕ} {j : Internal d} {R : Frame j}
    {X : Tariff.Auxiliary.{i}} {z : Ticket R e ⊕ X.Job}

def Meets (X : Tariff.Auxiliary.{i}) (z : Ticket R e ⊕ X.Job)
    (ok : X.Job → Prop) (l : List ((family R e X).Child z)) : Prop :=
  ∀ w ∈ l, Sum.elim (fun y : Ticket R e => GI.RAM.FrameTable.Pointwise y.frame) ok
    ((family R e X).next z w)

variable {ok : X.Job → Prop}

theorem meets_nil : Meets X z ok [] := fun _ hw => (List.not_mem_nil hw).elim

theorem Meets.append {s t : List ((family R e X).Child z)}
    (a : Meets X z ok s) (b : Meets X z ok t) : Meets X z ok (s ++ t) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (a w) (b w)

theorem Meets.mono {s : List ((family R e X).Child z)} {ok' : X.Job → Prop}
    (a : Meets X z ok s) (h : ∀ x, ok x → ok' x) : Meets X z ok' s := by
  intro w hw
  have he := a w hw
  cases hp : (family R e X).next z w with
  | inl y => rw [hp] at he; exact he
  | inr x => rw [hp] at he; exact h x he

theorem Meets.clear {s : List ((family R e X).Child z)} (a : Meets X z ok s) :
    Clear X z s :=
  a.mono (ok' := fun _ => True) (fun _ _ => True.intro)

end GI.Faithful.Ordinary.Frame.Mixed
