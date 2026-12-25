module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Short
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Listed
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Subsets
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Program

@[expose] public section

/-!
# Physical execution of the labelled branch

The only calls left to the surrounding interpreter are actual
short requests in its live domain. The proof covers both policies
for long fibres, including equality of the two candidate costs,
and all three kinds of active restriction.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

variable {α : Type} {Γ : Context α} {x : α → Fibre}

theorem Enabled.long (k : Enabled Γ x) (h : ∀ i, (x i).long)
    (port : Permit Γ (fun i => (x i).D) (fun i => (x i).task)) :
    RunsAt Γ (fun i => (x i).D) (fun i => (x i).task) := by
  apply Plays.cases (k.overflow h)
  · let e := @Subtype.val α (fun i => ¬ (x i).limited)
    have sub := k.weaken (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩
    exact sub.subsets (fun i => h (e i)) (fun i => i.property) (port.reindex e)
  · let e := @Subtype.val α (fun i => ¬ ¬ (x i).limited)
    have sub := k.weaken (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩
    exact sub.listed (fun i => h (e i)) (fun i => not_not.mp i.property) (port.reindex e)

theorem fibre : FibreSolver := by
  intro α Γ x k port
  apply Plays.cases (Fold.isLess k.degree k.arity)
  · let e := @Subtype.val α (fun i => (x i).long)
    have sub := k.weaken (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩
    exact sub.long (fun i => i.property) (port.reindex e)
  · let e := @Subtype.val α (fun i => ¬ (x i).long)
    have sub := k.weaken (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩
    exact sub.short (fun i => le_of_not_gt i.property) (port.reindex e)

theorem pairs : PairSolver := pair fibre

theorem point : Leaf.Solver := leaf pairs

theorem solver : Interpreter.Solver := Interpreter.solver point

theorem direct {r : Rates} {a : ℕ} : DirectRuns r a :=
  Interpreter.direct_of_leaf point

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

