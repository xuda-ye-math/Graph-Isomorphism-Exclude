module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Plan
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Local

@[expose] public section

/-!
# Uniform replay with a substituted service

The local service may make any number of external requests. Its
dialogue is expanded only in this specification. On the machine
the leaves consume the common reply tape directly.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.HeaderScale machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Faithful GI.Faithful.Inflated GI.Vector.Affine


open GI.Vector.Affine.Large

universe u

variable {k b : ℕ}

abbrev Budgeted (A : Family k) (b : ℕ) := ∀ d hd, (A d hd).Priced b

structure Stream (k : ℕ) where
  r : Request
  Q : Type u
  ask : Q → Bits
  ack : Q → Bits
  f : Service r.M k r.s
  path : Leaf r.M k r.s → List Q
  pre : List Q
  rem : List Q
  tail : Bits

namespace Stream

variable (z : Stream.{u} k) (A : Family k) (ha : Budgeted A b)

def plan := Large.reduce (A z.r.d z.r.hd) (ha z.r.d z.r.hd) z.r.x z.r.h

def next (w tail : Bits) : List z.Q → Bits
  | [] => returned w tail
  | q::_ => true :: z.ask q

def result := z.next (reply z.r.M (((z.plan A ha).tree.run z.f).data)) z.tail z.rem

structure Valid (E : Rule) : Prop where
  good : ∀ q ∈ (z.plan A ha).tree.requests z.f, q.Good (z.f q)
  leaf : ∀ q ∈ (z.plan A ha).tree.requests z.f, q.frame.points = z.r.M.points →
    ∀ (pre rem : List z.Q) (tail : Bits), pre ++ rem = z.path q → (rem ≠ [] → tail = []) →
      E (arguments z.r.head (wire q.frame q.job) (pre.flatMap z.ack ++ tail))
        (z.next (reply q.frame (z.f q)) tail rem)
  split : z.pre ++ z.rem = ((z.plan A ha).tree.requests z.f).flatMap z.path
  stop : z.rem ≠ [] → z.tail = []
  input : z.pre.flatMap z.ack ++ z.tail = z.r.tape

variable {E : Rule}

theorem run (h : z.Valid A ha E) {a j : ℕ}
    (cost : ∀ x y n, (rules A E).down x y → x.length ≤ n → y.length ≤ a*(n+1)^j) :
    Trace (rules A E) (room (allowance a j (baseCap z.r.d z.r.s (Fintype.card z.r.P)
      z.r.head.length z.r.tape.length))) (false :: z.r.input) (z.result A ha)
      (rank z.r.M.dimension) := by
  let R : Runtime z.r.d z.r.s k z.Q :=
    ⟨z.r.hd,A,E,z.ask,z.ack,z.r.caller,z.r.tape.length,a,j,cost⟩
  have he (w t : Bits) (l : List z.Q) : R.event w t l = z.next w t l := by cases l <;> rfl
  have hv : R.Verified (z.plan A ha) :=
    R.build (ha _ _) z.r.ordered z.r.x z.r.h (.start _)
  have hp := hv rfl z.f z.path fun q hq => ⟨h.good q hq,by
    intro eq pre rem tail split stop
    rw [he]
    exact h.leaf q hq eq pre rem tail split stop⟩
  have eq : R.tape z.pre z.tail = z.r.tape := h.input
  have run := hp z.pre z.rem z.tail h.split h.stop (by rw [eq])
  rw [he,eq] at run
  exact run.1

theorem compute {α : Type} {Γ : Formula.Context α} (f : α → Stream.{u} k)
    (small : SmallProgram A) (leaf : Effective E)
    (valid : ∀ i, (f i).Valid A ha E) (hx : Word Γ (fun i => (f i).r.input)) :
    Word Γ (fun i => (f i).result A ha) := by
  have impl := implementation small leaf
  obtain ⟨a,j,cost⟩ := Effective.bound (E := (rules A E).down) impl.down
  obtain ⟨hd,hs,_,hh,hv,ht⟩ := Request.read (fun i => (f i).r) hx
  refine impl.compute (fun i => (f i).run A ha (valid i) cost)
    ((Word.bit Γ false).append hx) (room_num a j hd hs hv.degree hh.length ht.length)
    (time_num hs) ?_
  intro i
  have := (f i).r.h.dimension
  unfold rank
  omega

end Stream

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
