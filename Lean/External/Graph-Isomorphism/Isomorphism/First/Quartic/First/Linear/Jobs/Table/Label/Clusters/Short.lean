module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Send

@[expose] public section

/-!
# The short branch

An absent assignment produces no request. A present assignment
produces the single rebased comparison prepared by the greedy scan.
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

namespace Fibre

variable (x : Fibre) (h : x.q ≤ x.D.x.d)

abbrev price := x.D.S.shortUnits x.z.p.P x.a * x.D.x.t.measure x.D.x.R ^ x.D.x.r.operation

include h

theorem short_eq : x.task =
    x.D.S.short x.D.x.r x.D.x.t x.z.p.P x.a x.z.padded x.u h := by
  unfold task Point.localMatch
  split
  · rfl
  exact False.elim (‹¬ _› h)

theorem failure (e : x.permutation = none) :
    x.task = .charge x.price (.done none) := by
  rw [x.short_eq h,Scope.short]
  split
  · rfl
  · rename_i m hm
    exact (Option.some_ne_none _ (hm.symm.trans e)).elim

theorem success (π : Perm x.q) (e : x.permutation = some π) :
    x.task = .charge x.price (x.send h (x.grid.success e)) := by
  rw [x.short_eq h,Scope.short]
  split
  · rename_i hn
    exact (Option.some_ne_none _ (e.symm.trans hn)).elim
  · rename_i m hm
    have eq : m = π := Option.some.inj (hm.symm.trans e)
    subst π
    rfl

end Fibre

variable {α : Type} {Γ : Context α} {x : α → Fibre}

theorem Enabled.short (k : Enabled Γ x) (h : ∀ i, (x i).q ≤ (x i).D.x.d)
    (live : Permit Γ (fun i => (x i).D) (fun i => (x i).task)) :
    RunsAt Γ (fun i => (x i).D) (fun i => (x i).task) := by
  apply Plays.option (z := fun i => (x i).permutation) k.missing
  · intro β e miss
    apply Plays.congr (Plays.done (Word.bit (Γ.reindex e) false))
    · intro i
      dsimp only
      rw [(x (e i)).failure (h (e i)) (miss i)]
      rfl
    · intro i
      dsimp only
      rw [(x (e i)).failure (h (e i)) (miss i)]
      rfl
  intro β e π found
  let a := fun i => (x (e i)).grid.success (found i)
  have eq := fun i => (x (e i)).success (h (e i)) (π i) (found i)
  have port := (live.reindex e).restrict
    (fun i => (x (e i)).D.used ((x (e i)).send (h (e i)) (a i))) (by
      intro i w hw
      dsimp only
      rw [eq i]
      exact hw)
  have sub := k.weaken (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩
  have word := sub.filled π found
  have run := sub.send (fun i => h (e i)) a word port
  apply Plays.congr run
  · intro i
    dsimp only
    rw [eq i]
    rfl
  · intro i
    dsimp only
    rw [eq i]
    rfl

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

