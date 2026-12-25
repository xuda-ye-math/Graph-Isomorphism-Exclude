module

public import Isomorphism.First.Quartic.Ordinary.Regular.Splice

@[expose] public section

/-!
# Four physical continuations for the ordinary dialogue

Every arm is a fixed block with a polynomial bound in the same root
limit. The structural dialogue has a separate bound, which also bounds
the saved words passed to the arms. The composed source restores the
caller and keeps both traces in their exact order.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.RAM.OrdinaryControl GI.Tasks
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

structure Routine where
  code : Block
  A : ℕ
  b : ℕ

def Routine.fee (r : Routine) (N : ℕ) := r.A * N^r.b

inductive Arm where
  | upper
  | early
  | late
  | active

def Arm.wrap (a : Arm) (v : Bits) : Bits :=
  match a with
  | .upper => false :: false :: v
  | .early => false :: true :: v
  | .late => true :: false :: v
  | .active => true :: true :: v

structure Controller where
  layers : Routine
  arm : Arm → Routine

namespace Controller

variable (c : Controller)

def selector := select (c.arm .upper).code (c.arm .early).code
  (c.arm .late).code (c.arm .active).code

def coefficient := (c.arm .upper).A + (c.arm .early).A + (c.arm .late).A + (c.arm .active).A

def power := (c.arm .upper).b + (c.arm .early).b + (c.arm .late).b + (c.arm .active).b

def combined : Routine where
  code := c.layers.code.substitute c.selector
  A := c.layers.A * (7+c.coefficient)
  b := c.layers.b+c.power

theorem uniform (a : Arm) {N : ℕ} (hN : 1 ≤ N) :
    (c.arm a).fee N ≤ c.coefficient * N^c.power := by
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right hN _)
  · unfold coefficient
    cases a <;> omega
  · unfold power
    cases a <;> omega

theorem charge {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ c.layers.fee N) :
    n * (6+c.coefficient * N^c.power+1) ≤ c.combined.fee N := by
  unfold Routine.fee combined
  dsimp only
  rw [pow_add,Nat.mul_mul_mul_comm]
  refine Nat.mul_le_mul hn ?_
  rw [Nat.add_mul]
  have h : 1 ≤ N^c.power := Nat.one_le_pow _ _ hN
  omega

universe u v

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}
    {W : Wire B R} {P : B.Program R} {f : ∀ z, R z} {x : B.Node} {k d : ℕ}

theorem select_run {a : Arm} {N : ℕ} {input output : Bits} {l z} (hN : 1 ≤ N)
    (h : Run W P f x k d (c.arm a).code input output l z (c.layers.fee N) ((c.arm a).fee N)) :
    Run W P f x k d c.selector (a.wrap input) output l z (c.layers.fee N)
      (6+c.coefficient*N^c.power) := by
  have h' := h.weaken le_rfl (c.uniform a hN)
  rw [show 6+c.coefficient*N^c.power = 3+(3+c.coefficient*N^c.power) by omega]
  cases a with
  | upper => exact Run.dispatch false (Run.dispatch false h')
  | early => exact Run.dispatch false (Run.dispatch true h')
  | late => exact Run.dispatch true (Run.dispatch false h')
  | active => exact Run.dispatch true (Run.dispatch true h')

theorem local_run {X : Type*} {arm : X → Arm} {input output : X → Bits}
    {start : Bits} {path : List X} {N n : ℕ} {visits : X → List (B.Child x)}
    {requests : X → List Q} (hN : 1 ≤ N)
    (h : Eval (schedule k d (fun q => (arm q).wrap (input q)) output)
      c.layers.code (slot start) (slot (W.result P f x)) path n)
    (hn : n ≤ c.layers.fee N)
    (hc : path.flatMap visits = P.trace x f)
    (hq : path.flatMap requests = (P.execute x).requests f)
    (g : ∀ q ∈ path, Run W P f x k d (c.arm (arm q)).code (input q) (output q)
      (visits q) (requests q) (c.layers.fee N) ((c.arm (arm q)).fee N)) :
    W.Local P f x k d c.combined.code start (c.combined.fee N) := by
  obtain ⟨l,hl,hr,run⟩ := splice (children := visits) (queries := requests) h hn
    (fun q hq => c.select_run hN (g q hq))
  obtain ⟨m,hm,b⟩ := run [] le_rfl
  rw [held_empty,held_empty] at hm
  exact ⟨l,m,hm,b.trans (c.charge hN hn),hl.trans hc,hr.trans hq⟩

end Controller
end GI.Quartic.OrdinaryRAM.Regular

