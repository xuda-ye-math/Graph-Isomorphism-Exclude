module

public import Isomorphism.LogSquared.WideRAM.Compile
public import GIReduce.Bound.LogSquared.Wide.Passes

@[expose] public section

/-!
# Identification with a request of the actual whole-frame traversal

Only the projection depends on the enlarged width. Every proposed
child is a faithful problem at the original degree.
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

structure Site (c : Rules) (w : ℕ) where
  d : ℕ
  hd : 5 ≤ d
  j : Internal d
  z : Wide.Packet (whole j) c w

structure Projections (c : Rules) (w : ℕ) where
  use : ∀ d, 5 ≤ d → Project (width d w) c.index
  correct : ∀ d h, (use d h).Correct

abbrev Responses := ∀ d : ℕ, 5 ≤ d → ∀ x : Faithful.Input d, x.Reply

namespace Site

variable (P : Projections c w) (f : Responses) (x : Site c w)

def phase : Phase where
  d := x.d
  D := width x.d w
  m := x.j.measure
  r := x.z.val
  h := x.z.property.classOK
  z := ((P.use x.d x.hd).run _ _ (projection_allowed x.z)).1
  good := P.correct _ x.hd _ _ (projection_allowed x.z)
  f y := f x.d x.hd y.val

def step (e : ℕ) :=
  localStep x.hd e (P.use x.d x.hd) (P.correct _ x.hd) x.j x.z

def answer (e : ℕ) := (x.step P e).run (fun y : GI.Quartic.Second (params c w e) x.j => f x.d x.hd y.val)

theorem same (e : ℕ) :
    (x.phase P f).result = x.z.val.wireReply (x.answer P f e) := by
  rw [answer,step,localStep,Query.reindex_run]
  rfl

theorem good (e : ℕ) (hf : ∀ d h (y : Faithful.Input d), y.Good (f d h y)) :
    x.z.val.Good (x.answer P f e) :=
  local_good x.hd e (P.use x.d x.hd) (P.correct _ x.hd) x.j
    (fun y : GI.Quartic.Second (params c w e) x.j => f x.d x.hd y.val) x.z (fun y _ => hf _ _ y.val)

def size := x.j.measure

theorem bound :
    Paid (size (c := c) (w := w)) (Phase.param (phase P f)) (fun y => (y.phase P f).N) := by
  refine ⟨(Exact.box c).param,(Exact.box c).size,fun y => ?_⟩
  rw [LogSquaredBudget.scale]
  exact local_bound y.z

end Site

end GI.LogSquared.Wide.Wire
end
