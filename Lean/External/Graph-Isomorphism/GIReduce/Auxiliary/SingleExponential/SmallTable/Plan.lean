module

public import GIReduce.Auxiliary.SingleExponential.SmallTable.Intersection
public import GIReduce.Table.Quartic.Ordinary
public import GIReduce.Table.Fixed.Direct

@[expose] public section

/-!
# Tables with a small faithful action

Keep one parent per faithful letter. The extra inert columns force
the listed branch, while every parent stabilizer acts trivially on
its children. This makes the local width zero for all row counts.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Tables.SingleExponential

open GI.Faithful GI.Position GI.Position.Batches

namespace Plan

open GI.Tables.Fixed GI.Tables.Fixed.Quartic GI.Tables.Label

variable {G : Type} [Group G] {s : ℕ} (R : Numbered s s G) (t : Tables.Input G)

/-- The operation exponent prices one primitive instruction.
The complete bounds with the external exponential factor are in Price. -/
def rates : Rates := ⟨⟨⟨0,46⟩,⟨0,43⟩,⟨0,26⟩⟩,⟨0,1⟩,1⟩

def column := RightAction.ofPerm R.action

def leaf : Layer (column R) (column R) where
  parent := id
  covers := Function.surjective_id
  respects _ _ := rfl

theorem leaf_order (j : Fin s) :
    Nat.card ((leaf R).children j).action.toPerm.range ≤ 2 ^ 0 := by
  have h := (leaf R).order_by j (fun _ => ()) (by
    intro g h _ x hx
    change x = j at hx
    subst x
    have hg := g.property
    have hh := h.property
    rw [RightAction.mem_stabilizer] at hg hh
    exact hg.trans hh.symm)
  simpa using h

def children := Copies.points (column R) s

def layer : Layer (children R) (column R) := Copies.layer (leaf R) s

theorem listed : ListedLayer (layer R) s :=
  Copies.listed (leaf R) s le_rfl fun j =>
    (leaf_order R j).trans (Nat.pow_le_pow_right (by decide) (Nat.zero_le s))

theorem order (j : Fin s) : Nat.card ((layer R).children j).action.toPerm.range ≤ 2 ^ 0 :=
  (Copies.order (leaf R) s j).trans (leaf_order R j)

theorem kernel : (children R).toPerm.ker ≤ t.action.toPerm.ker := by
  rw [children,Quartic.Copies.kernel,column,RightAction.toPerm_ofPerm,
    (MonoidHom.ker_eq_bot_iff _).mpr R.injective]
  exact bot_le

def cells : Cells G t.rows := fun i j => shrink R (t.cell i j)

theorem small : SmallCells s (cells R t) := fun _ _ => shrink_compact R _

theorem entries_eq : entries (cells R t) = entries t.cell :=
  funext fun _ => funext fun _ => shrink_exact R _

def replies : Replies R rates t := fun q => Letters.answer R q.val

variable (hs : 1 ≤ s)

include hs in
theorem positive : 1 ≤ (s+1)*s := Nat.mul_pos (Nat.succ_pos _) hs

def command : Cmd R rates t (Answer G) :=
  Label.Orbit.solve (Scope.self R) rates t hs t.action (positive hs)
    (.listed (order R)) (kernel R t) (cells R t)

theorem pairs : OnlyPairs (command R t hs) :=
  OnlyPairs.induced (Scope.self R) rates t hs t.action (positive hs)
    (listed R) (order R) (kernel R t) (cells R t)

theorem ordinary (f : Replies R rates t) :
    ∀ q ∈ (command R t hs).requests f, q.val.problem.q = 1 ∧ q.val.extra = noExtra s :=
  (pairs R t hs).ordinary f

def answer : Answer G := (command R t hs).run (replies R t)

theorem good : t.Good s (answer R t hs) := by
  have hc : Compatible t.action (entries (cells R t)) := (entries_eq R t).symm ▸ t.compatible
  have hv : Valid (replies R t) (command R t hs) := fun q _ => Letters.good R q.val
  have he := Label.Orbit.solve_exact (Scope.self R) rates t hs t.action (positive hs)
    (.listed (order R)) (kernel R t) (cells R t) (replies R t) hc hv
  rw [entries_eq] at he
  exact ⟨he,Label.Orbit.solve_compact (Scope.self R) rates t hs t.action (positive hs)
    (.listed (order R)) (kernel R t) (cells R t) (replies R t)⟩

end Plan

end GI.Tables.SingleExponential
