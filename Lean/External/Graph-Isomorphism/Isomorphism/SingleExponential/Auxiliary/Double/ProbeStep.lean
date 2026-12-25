module

public import Isomorphism.SingleExponential.Auxiliary.Double.Arrive
public import Isomorphism.SingleExponential.Auxiliary.Double.Schedule
public import Isomorphism.SingleExponential.Auxiliary.Site.Response
public import Isomorphism.SingleExponential.Auxiliary.Components.Batch

@[expose] public section

/-!
# A single comparison on a projected label domain

The new problem starts with an empty history. Its charged dimension
is unchanged and the degree drops by a quarter. The query reads the
actual child's coset, with its original representative and list order.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest

abbrev parent (w : Site) := Components.entries.ordinary w.j w.x
abbrev Step (w : Site) (c : ℕ) := w.parent.Instruction Components.entries.normal c

variable {c : ℕ}

def Bounded (w : Site) (s : w.Step c) : Prop :=
  ∀ (f : Components.entries.Steps c) {j : (Components.entries.contract f).Job},
    j ∈ (Components.entries.contract f).requests w.parent s →
      Components.entries.space (Contract.Job.node (Components.entries.contract f) j).p ≤ w.j.env

namespace Probe

variable {w : Site} (p : w.Probe)

abbrev root := Contract.root (B := history) (read := Components.entries.read)
  (.inl p.job) p.job.listed p.job.top

theorem allowed : (Kind.fresh (x := w.parent.size) p.positive).allows c p.root.size := by
  refine ⟨p.smaller,?_⟩
  change 8 * p.job.dimension ≤ 2 ^ (c * w.j.degree) * (8 * w.j.dimension)
  rw [p.same]
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

def reply (r : p.root.Answer) : p.job.q.Reply :=
  ⟨r.answer,r.exact.trans (Contract.root_target _ _ _),r.short⟩

def batch (c : ℕ) : Batch w.parent c where
  k := .fresh p.positive
  n := 1
  count := Nat.two_pow_pos _
  issue _ := ⟨p.root,p.allowed⟩
  back r := p.convert (p.reply (r 0))

def instruction (c : ℕ) : w.Step c := (p.batch c).instruction Components.entries.normal

theorem bounded : w.Bounded (p.instruction c) :=
  fun f {_} hj => (p.batch c).preserves (Components.entries.contract f) Components.entries.space
    (fun _ => p.compact) hj

variable {α : Type} {Γ : Context α} {w : α → Site} {p : ∀ i, (w i).Probe}

theorem Ready.send (h : Ready Γ w p) (f : Components.entries.Steps c) :
    Adaptive.Visible (Components.entries.encoding f) Γ (fun i => (p i).root) :=
  Components.entries.arrive f (fun i => (p i).job) (fun i => (p i).root.frame)
    h.read h.degree h.budget
    (Adaptive.TreeWire.initial (fun i => (p i).job.charged) h.degree h.budget)
    (fun i => Components.entries.initial_list (p i).job) (fun _ => rfl)

theorem Ready.handles (h : Ready Γ w p) (f : Components.entries.Steps c) :
    Adaptive.HandlesInstruction (Components.entries.encoding f) Γ (fun i => (w i).parent)
      (fun i => (p i).instruction c) := by
  refine Adaptive.HandlesInstruction.batch (Components.entries.encoding f) (fun i => (p i).batch c)
    (Num.const _ 1) ?_ ?_
  · intro β e _ _
    exact ((h.send f).compare.reindex e)
  · intro β e replies
    have hr := Adaptive.BatchRAM.get replies (fun _ => (0 : Fin 1)) (Num.const _ 0)
    let r (i : β) := (p (e i)).reply ((Components.entries.contract f).solve (p (e i)).root).value
    apply (h.back e r hr).congr
    intro i
    exact (Components.entries.ordinary_verdict _ _).symm

end Probe

end GI.RAM.Auxiliary.SingleExponential.Double.Site
