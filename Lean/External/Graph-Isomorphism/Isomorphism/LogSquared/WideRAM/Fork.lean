module

public import Isomorphism.LogSquared.WideRAM.Motion

@[expose] public section

/-!
# Forking at the exact choice of auxiliary action

Two branches share the same single-row intersection procedure.
The continuation receives the original frame and the failure proof.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}

variable (U : ∀ x : Job, Origin.Continuation c w x.hd)
    (hc : c.prices.bits = Origin.bits w p) (r : ℕ)

def Simple (P : Projections c w) (f : Responses) (e : ℕ)
    (hc : c.prices.bits = Origin.bits w p) (r : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Reads Δ y →
    ∀ a : ∀ i, (y i).Motion c w p, Access Δ y a →
      Replay Δ y P f e (fun i => (a i).query hc r)

def Remaining (P : Projections c w) (f : Responses) (e : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Reads Δ y →
    ∀ h : ∀ i, Origin.Residual (y i).F c (y i).hd,
      Replay Δ y P f e (fun i => (U (y i)).expand (y i).j (y i).F
        (y i).exact (h i))

def compiled (x : Job) := ((U x).compile hc r).expand x.j x.F x.exact

theorem after_pure (hy : Reads Γ y) (hn : ∀ i, ¬ Origin.pureTest (y i).F = true)
    (quick : Simple P f e hc r) (deep : Remaining U P f e) :
    Replay Γ y P f e (fun i => compiled U hc r (y i)) := by
  have test := hy.accept c
  apply Replay.split test
  · intro β g h
    have ha := orbit_access (y := y ∘ g) c w p (hy.reindex g) h
    apply (quick _ (hy.reindex g) _ ha).charged (fun i => (y (g i)).j.measure^r)
    intro i
    exact chosen _ hc r _ _ (orbit_select _ c w p _ (hn (g i)) (h i).1 (h i).2)
  · intro β g h
    have hr := fun i => (gate_failed _ c (y (g i)).hd).mpr ⟨hn (g i),h i⟩
    apply (deep _ (hy.reindex g) hr).charged (fun i => (y (g i)).j.measure^r)
    exact fun i => skipped _ hc r _ (hr i)

theorem walk (A : Family c w)
    (ha : ∀ x : Job, A.use x.d x.hd = (U x).compile hc r)
    (quick : Simple P f e hc r) (deep : Remaining U P f e) : Traversable A P f e := by
  intro β Δ y hy
  have eq : (fun i => (y i).script A) = (fun i => compiled U hc r (y i)) := by
    funext i
    rw [script,ha]
    rfl
  rw [eq]
  apply Replay.split hy.pure
  · intro γ g h
    have ht := empty_access (Γ := Δ.reindex g) (y := y ∘ g) c w p h
    apply (quick _ (hy.reindex g) _ ht).charged (fun i => (y (g i)).j.measure^r)
    exact fun i => chosen _ hc r _ _ (pure_select _ c w p _ (h i))
  · exact fun g h => after_pure U hc r (hy.reindex g) h quick deep

theorem fork (A : Family c w)
    (ha : ∀ x : Job, A.use x.d x.hd = (U x).compile hc r)
    (quick : Simple P f e hc r) (deep : Remaining U P f e) : WholeJob.Visible A P f e :=
  outer _ _ _ _ (walk U hc r A ha quick deep)

end Job

end GI.LogSquared.Wide.Wire
end
