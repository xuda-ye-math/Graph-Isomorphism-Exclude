module

public import Isomorphism.First.Quartic.Ordinary.Regular.Controller

@[expose] public section

/-!
# Three routines for the affine arm of a regular ticket

The first bit separates a confined top problem from an active equation.
Only an active equation carries the second bit. It distinguishes a
principal origin from a perfect-section seed. Dispatch preserves both
logs and the word saved by the layer traversal.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

inductive Mode
  | top
  | linear
  | perfect

def Mode.tag (p : Mode) (w : Bits) : Bits :=
  match p with
  | .top => false :: w
  | .linear => true :: false :: w
  | .perfect => true :: true :: w

structure Cases where
  top : Routine
  linear : Routine
  perfect : Routine

namespace Cases

variable (C : Cases)

def select : Mode → Routine
  | .top => C.top
  | .linear => C.linear
  | .perfect => C.perfect

def routine : Routine where
  code := OrdinaryControl.choose C.top.code (OrdinaryControl.choose C.linear.code C.perfect.code)
  A := 6+C.top.A+C.linear.A+C.perfect.A
  b := C.top.b+C.linear.b+C.perfect.b

theorem charged (p : Mode) {N : ℕ} (hN : 1 ≤ N) :
    6+(C.select p).fee N ≤ C.routine.fee N := by
  have hp : 1 ≤ N^C.routine.b := Nat.one_le_pow _ _ hN
  have hb : (C.select p).b ≤ C.routine.b := by
    cases p <;> simp only [select,routine] <;> omega
  have hg := Nat.mul_le_mul_left (C.select p).A (Nat.pow_le_pow_right hN hb)
  unfold Routine.fee
  change _ ≤ (6+C.top.A+C.linear.A+C.perfect.A)*N^C.routine.b
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  cases p <;> simp only [select] at * <;> omega

universe u v

variable {B : GI.Tasks.Branch.{u,v,0}} {Q : Type} {R : Q → Type}
    {W : Wire B R} {P : B.Program R} {f : ∀ z, R z} {x : B.Node}
    {m d N limit : ℕ} {input output : Bits} {l z}

theorem dispatch (p : Mode) (hN : 1 ≤ N)
    (h : Run W P f x m d (C.select p).code input output l z limit ((C.select p).fee N)) :
    Run W P f x m d C.routine.code (p.tag input) output l z limit (C.routine.fee N) := by
  suffices Run W P f x m d C.routine.code (p.tag input) output l z limit
      (6+(C.select p).fee N) from this.weaken le_rfl (C.charged p hN)
  rw [show 6+(C.select p).fee N = 3+(3+(C.select p).fee N) by omega]
  cases p with
  | top => exact Run.dispatch false (h.weaken le_rfl (Nat.le_add_left _ _))
  | linear => exact Run.dispatch true (Run.dispatch false h)
  | perfect => exact Run.dispatch true (Run.dispatch true h)

end Cases
end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
