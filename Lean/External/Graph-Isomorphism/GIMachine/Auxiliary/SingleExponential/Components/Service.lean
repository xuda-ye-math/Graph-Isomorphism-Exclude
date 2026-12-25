module

public import GIReduce.Table.Entries
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# A compatible table on an additional action

The exponential allowance refers to the faithful letters alone.
The ordered generators give two lists of permutations, on the letters
and on the rows. A cell is read from its two numbered positions.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful

structure Problem where
  G : Type
  [group : Group G]
  [decG : DecidableEq G]
  s : ℕ
  u : G →* Perm s
  faithful : Function.Injective u
  gens : List G
  top : listGroup gens = ⊤
  t : Tables.Input G
  bound : ∀ i j b, t.cell i j = some b → b.generators.length ≤ (s+1)^2

attribute [instance] Problem.group Problem.decG

namespace Problem

variable (q : Problem)

instance finite : Finite q.G := Finite.of_injective q.u q.faithful

abbrev Index := Fin q.t.rows
abbrev cell (i j : q.Index) := Solvable.reply q.u (q.t.cell i j)

end Problem

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}

structure Visible (Γ : Formula.Context α) (q : α → Problem) : Prop where
  degree : Num Γ (fun a => (q a).s)
  budget : Num Γ (fun a => 2 ^ (q a).s)
  rows : Num Γ (fun a => (q a).t.rows)
  labels : PermList Γ (fun a => (q a).gens.map (q a).u)
  action : PermList Γ (fun a => (q a).gens.map (q a).t.action.toPerm)
  cells : ∀ {β : Type} {Δ : Formula.Context β} {f : β → α}, Inclusion Γ Δ f →
    ∀ i j : ∀ b, (q (f b)).Index, Num Δ (fun b => (i b).val) → Num Δ (fun b => (j b).val) →
      Word Δ (fun b => (q (f b)).cell (i b) (j b))

namespace Visible

variable {q : α → Problem} (h : Visible Γ q)
include h

theorem weaken {f : β → α} (i : Inclusion Γ Δ f) : Visible Δ (q ∘ f) where
  degree := h.degree.weaken i
  budget := h.budget.weaken i
  rows := h.rows.weaken i
  labels := Word.weaken h.labels i
  action := Word.weaken h.action i
  cells j := h.cells (f := f ∘ _) ⟨j.port ∘ i.port,fun k b =>
    (j.value (i.port k) b).trans (i.value k _)⟩

theorem cell (i j : ∀ a, (q a).Index) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => (q a).cell (i a) (j a)) :=
  h.cells (f := id) ⟨id,fun _ _ => rfl⟩ i j hi hj

end Visible

structure Solver where
  run : ∀ q : Problem, Tables.Answer q.G
  good : ∀ q : Problem, q.t.Good q.s (run q)
  physical : ∀ {α : Type} {Γ : Formula.Context α} {q : α → Problem}, Visible Γ q →
    Word Γ (fun a => Solvable.reply (q a).u (run (q a)))

end GI.RAM.Auxiliary.SingleExponential.SmallTable
