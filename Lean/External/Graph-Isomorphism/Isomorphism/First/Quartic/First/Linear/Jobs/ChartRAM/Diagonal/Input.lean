module

public import GIMachine.Quartic.RowDiagonal.Intake
public import GIReduce.Bound.Ordinary.Diagonal.Paired

@[expose] public section

/-!
# Visible columns of a paired linked problem

Keep the two side actions on the original point domain. From these
columns the diagonal and the disjoint union can both be built without
naming elements of either abstract group.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

variable {α β : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {x : ∀ i, Linked.Paired (d i) (m i) (s i) (k i) (n i) (G i) (Q i)}


structure PairData (Γ : Context α)
    (x : ∀ i, Linked.Paired (d i) (m i) (s i) (k i) (n i) (G i) (Q i)) : Prop where
  parameter : Num Γ d
  degree : Num Γ m
  topDegree : Num Γ s
  rowCount : Num Γ k
  pointCount : Num Γ n
  cover : PermList Γ (fun i => (x i).generators.map (x i).cover)
  top : PermList Γ (fun i => (x i).generators.map ((x i).numbered.action.comp (x i).B.top))
  numbered : PermList Γ (fun i => (x i).numbered.gens.map (x i).numbered.action)
  rows : PermList Γ (fun i => (x i).numbered.gens.map (x i).B.rows.toPerm)
  side : ∀ r : Fin 2, PermList Γ (fun i => (x i).generators.map ((x i).B.side r).toPerm)
  incidence : Word Γ (fun i => (List.ofFn fun j => List.ofFn ((x i).incidence j)).flatten)

namespace PairData

variable (h : PairData Γ x)
include h


theorem pull {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) : PairData Δ (fun b => x (e b)) :=
  ⟨h.parameter.pull e r he,h.degree.pull e r he,h.topDegree.pull e r he,h.rowCount.pull e r he,
   h.pointCount.pull e r he,Word.pull h.cover e r he,Word.pull h.top e r he,
   Word.pull h.numbered e r he,Word.pull h.rows e r he,fun a => Word.pull (h.side a) e r he,
   h.incidence.pull e r he⟩

theorem reindex (e : β → α) : PairData (Γ.reindex e) (fun i => x (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (l : α → ℕ) : PairData (Γ.bindFin l) (fun z => x z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end PairData
end GI.RAM.Quartic.Focus

