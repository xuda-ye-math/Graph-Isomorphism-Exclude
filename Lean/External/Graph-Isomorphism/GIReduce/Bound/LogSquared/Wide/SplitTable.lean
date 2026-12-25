module

public import GIReduce.Bound.LogSquared.Wide.SplitRoom
public import GIReduce.LogSquared.Tables.Tower

@[expose] public section

/-!
# Tables on a split presentation

The only relation of the identity map is trivial. Apply the same
projection pair on every level of a supplied tower. Shrink the
answer even in the one-row case, where the input cell may be long.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Tables GI.Faithful.Ordinary.Table.Local
namespace SplitFrame
variable {G : Type} [Group G] {s t n : ℕ} {R : Numbered d s G} (S : Split R)

open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {S} (h : Fits S F c w u N t) (x : Tables.Input G)

theorem empty : listGroup ([] : List G) = (MonoidHom.id G).ker := by
  ext g
  simp [listGroup]

theorem faithful {n : ℕ} (ρ : RightAction G (Fin n)) :
    (MonoidHom.id G).ker ≤ ρ.toPerm.ker := by
  intro g hg
  have : g = 1 := hg
  rw [this]
  exact Subgroup.one_mem _

theorem stable : Row.Rows (MonoidHom.id G).ker x.cell := by
  intro i j g a hg ha
  have : a = 1 := ha
  rwa [this,one_mul]

variable {V : ℕ} (T : Star.Tower t V x.action) (f : Inputs F c w u)

def climb : Dialogue F c w u (Answer G) :=
  (Gate.send h.cap (Star.climb R (port h) [] empty T (faithful _) x.cell)).bind
    (fun y => .done (shrink R y))

theorem climbed :
    ((climb h x T).requests f).length ≤ x.rows^3 ∧
    Compact s ((climb h x T).run f) ∧
    (Checks f (climb h x T) → x.Good s ((climb h x T).run f)) := by
  have hb := Star.climb_budget R (port h) [] empty T (faithful _) x.cell (Gate.replies h.cap f)
  obtain ⟨hc,hv⟩ := Gate.trace h.cap f _ _ _ _ hb
  simp only [Checks,climb,Query.requests_bind,Query.requests,List.append_nil,Query.run_bind,
    Query.run]
  refine ⟨hc,shrink_compact _ _,fun ok => ⟨(shrink_exact _ _).trans ?_,shrink_compact _ _⟩⟩
  refine (congrArg (fun y : Answer G => (GeneratorCoset.interpret y).solutions)
    (Gate.run h.cap f (Star.climb R (port h) [] empty T (faithful _) x.cell))).trans ?_
  exact Star.climb_exact R (port h) [] empty T (faithful _) x.cell (Gate.replies h.cap f)
    x.compatible.ternary (stable x) (hv ok)

end SplitFrame
end GI.LogSquared.Wide
end
