module

public import Isomorphism.First.Quartic.Ordinary.Residual.Mixed
public import Isomorphism.First.Quartic.Ordinary.Residual.Dispatch

@[expose] public section

/-!
# Local obligations of the ordinary and auxiliary blocks

The root may be reached from either physical entry. Subsequent jobs
need only be handled along the actual visited path. Both bodies see
their own payload after removal of the dispatch bit.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

structure Kernels where
  ordinary : Block
  extra : Block
  A : ℕ
  b : ℕ
  C : ℕ
  t : ℕ

namespace Kernels

universe u

variable (K : Kernels)

def code := dispatch K.ordinary K.extra
def factor := 3 + K.A + K.C
def power := K.b + K.t

theorem prices (N : ℕ) (hn : 1 ≤ N) :
    3 + K.A * N ^ K.b ≤ K.factor * N ^ K.power ∧
    3 + K.C * N ^ K.t ≤ K.factor * N ^ K.power := by
  have h₀ : 1 ≤ N ^ K.power := Nat.one_le_pow _ _ hn
  have h₁ := Nat.mul_le_mul_left K.A (Nat.pow_le_pow_right hn (Nat.le_add_right K.b K.t))
  have h₂ := Nat.mul_le_mul_left K.C (Nat.pow_le_pow_right hn (Nat.le_add_left K.t K.b))
  unfold power at h₀
  rw [factor, power, Nat.add_mul, Nat.add_mul]
  omega

variable {d m e : ℕ} {j : Internal d} {R : Frame j} {c : Rules} {X : Tariff.Auxiliary.{u}}
    (A : AuxWire X)
    (P : (Mixed.family R e X).Program (fun z : R.Request c => z.val.Reply))
    (f : ∀ z : R.Request c, z.val.Reply) (he : R.Exact) (hm : 0 < R.taskMass)

abbrev root (R : Frame j) (e : ℕ) (X : Tariff.Auxiliary.{u}) (he : R.Exact)
    (hm : 0 < R.taskMass) : (Mixed.family R e X).Node := .inl (Mixed.Ticket.initial R he hm)

def limit := 2 + d + j.measure + (packet R).length + (P.execute (root R e X he hm)).localCost f

def Handles (m : ℕ) : Prop :=
  ∀ N, limit P f he hm ≤ N →
    (∀ y : Mixed.Ticket R e, Reach P f (root R e X he hm) (.inl y) →
      (A.wire R e c).Local P f (.inl y) m d K.ordinary (regular R y) (K.A * N ^ K.b)) ∧
    (∀ z : X.Job, Reach P f (root R e X he hm) (.inr z) →
      (A.wire R e c).Local P f (.inr z) m d K.extra (A.input z) (K.C * N ^ K.t))

theorem execute (h : K.Handles A P f he hm m) :
    (A.wire R e c).Executes P f (root R e X he hm) m d K.code
      (K.factor * (limit P f he hm) ^ K.power) := by
  let N := limit P f he hm
  obtain ⟨ord,aux⟩ := h N le_rfl
  obtain ⟨ho,ha⟩ := K.prices N (by unfold N limit; omega)
  apply Wire.execute
  intro x hx
  cases x with
  | inl y =>
    exact Wire.Local.selected (b := false) (regular := K.ordinary)
      (auxiliary := K.extra) (ord y hx) ho
  | inr z =>
    exact Wire.Local.selected (b := true) (regular := K.ordinary)
      (auxiliary := K.extra) (aux z hx) ha

end Kernels

end GI.Quartic.OrdinaryRAM
