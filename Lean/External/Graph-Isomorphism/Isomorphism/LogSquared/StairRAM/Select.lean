module

public import Isomorphism.LogSquared.StairRAM.Exchange

@[expose] public section

/-!
# The remaining branch after both cheap exits

Only a failed numerical test starts the recursive tree.
The cost of traversing affordable layers is already in the dialogue.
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


open GI.Quartic.Large.Linear.Engine (Given)
open GI.Faithful.Layer

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42)

variable (U : ∀ x : Job, Stair.Continuation c w x.hd)

def HardReplay (P : Projections c w) (f : Responses) (e : ℕ) : Prop :=
  ∀ {β : Type} {Δ : Context β} (y : β → Job), Reads Δ y →
    ∀ h : ∀ i, Stair.Hard (y i).F (y i).hd c,
      Replay Δ y P f e (fun i => (U (y i)).expand (y i).j (y i).F
        (y i).exact (h i))

theorem select (r : ℕ) (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u))
    (deep : HardReplay U P f e) :
    Remaining (fun x => (U x).compile hc hp r) P f e := by
  intro β Δ y hy h
  apply Replay.split (FrameScan.test hy c)
  · intro γ g ht
    have he := affordable (P := P) (e := e) hc hp (hy.reindex g) hf ht r
    convert he using 1
    funext i
    exact dite_eq_left (ht i)
  intro γ g ht
  apply (deep _ (hy.reindex g) (fun i => ⟨h (g i),ht i⟩)).charged
    (fun i => Stair.fee (y (g i)).F (y (g i)).hd r 0)
  intro i
  exact dite_eq_right (ht i)

theorem traverse_of_hard (r : ℕ) (A : Family c w)
    (ha : ∀ x : Job, A.use x.d x.hd = ((U x).compile hc hp r).compile hc r)
    (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u))
    (deep : HardReplay U P f e) : Traversable A P f e :=
  walk _ hc r A ha (simple hc P e r hf) (select hc hp U r hf deep)

theorem visible_of_hard (r : ℕ) (A : Family c w)
    (ha : ∀ x : Job, A.use x.d x.hd = ((U x).compile hc hp r).compile hc r)
    (hf : ∀ d h (u : Faithful.Input d), u.Good (f d h u))
    (deep : HardReplay U P f e) : WholeJob.Visible A P f e :=
  fork _ hc r A ha (simple hc P e r hf) (select hc hp U r hf deep)

end Job

end GI.LogSquared.Wide.Wire
end
