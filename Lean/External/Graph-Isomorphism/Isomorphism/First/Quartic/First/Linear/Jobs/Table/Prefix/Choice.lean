module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Input

@[expose] public section

/-!
# Selecting the primitive branch and undoing the parent transport

The commutativity test is run on the first factor computed from the
adjusted matrix. Only the chosen branch inherits the physical port.
The branch result belongs to the source stabilizer and is translated
back to the original faithful numbering on return.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

def AffineRuns (r : Rates) (a : ℕ) : Prop :=
  ∀ {α : Type} {Γ : Context α} (z : α → Scene r a), Visible Γ z →
    ∀ h : ∀ i, IsMulCommutative (z i).factor.U,
    Live Γ z (fun i => (z i).affine (h i)) → Runs Γ z (fun i => (z i).affine (h i))

def DirectRuns (r : Rates) (a : ℕ) : Prop :=
  ∀ {α : Type} {Γ : Context α} (z : α → Scene r a), Visible Γ z →
    ∀ h : ∀ i, ¬ IsMulCommutative (z i).factor.U,
    Live Γ z (fun i => (z i).direct (h i)) → Runs Γ z (fun i => (z i).direct (h i))

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α} {z : α → Scene r a}
    (affine : AffineRuns r a) (direct : DirectRuns r a)

include affine direct

theorem choose (v : Visible Γ z) (h : Live Γ z (fun i => (z i).choose)) :
    Runs Γ z (fun i => (z i).choose) := by
  apply Plays.ifTest v.test
  · intro β e ok
    have eq : (fun i => (z (e i)).choose) = (fun i => (z (e i)).affine (ok i)) :=
      funext (fun i => (z (e i)).yes (ok i))
    have port : Live (Γ.reindex e) (fun i => z (e i)) (fun i => (z (e i)).choose) :=
      h.reindex e
    change Runs (Γ.reindex e) (fun i => z (e i)) (fun i => (z (e i)).choose)
    rw [eq] at port ⊢
    exact affine _ (v.reindex e) ok port
  intro β e no
  have eq : (fun i => (z (e i)).choose) = (fun i => (z (e i)).direct (no i)) :=
    funext (fun i => (z (e i)).no (no i))
  have port : Live (Γ.reindex e) (fun i => z (e i)) (fun i => (z (e i)).choose) :=
    h.reindex e
  change Runs (Γ.reindex e) (fun i => z (e i)) (fun i => (z (e i)).choose)
  rw [eq] at port ⊢
  exact direct _ (v.reindex e) no port

theorem solve (v : Visible Γ z)
    (h : Ready Γ (fun i => (z i).x) (fun i => (z i).solve)) :
    Executes Γ (fun i => (z i).x) (fun i => (z i).solve) := by
  have port := h.restrict (fun i => (z i).x.used (z i).choose) (by
    intro i w hw
    change w ∈ (z i).solve.requests (z i).f
    rw [← (z i).requests]
    exact hw)
  have call := choose affine direct v port
  have out := Plays.finish call
    (v := fun i => Graph.FirstPlans.Frame.Layers.backOutput (z i).y
      ((z i).choose.run (z i).f))
    (fun e ans => (v.reindex e).restore (fun i => (z (e i)).choose.run (z (e i)).f) ans)
  exact Plays.congr out (fun i => congrArg (List.flatMap (z i).script) (z i).requests)
    (fun i => (z i).restored.symm)

end GI.Quartic.TableRAM.Primitive

