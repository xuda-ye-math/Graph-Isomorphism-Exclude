module

public import GITheory.Auxiliary.SingleExponential.Recursion.Delay
public import GIMachine.Auxiliary.SingleExponential.Double.Site
public import GIReduce.Auxiliary.SingleExponential.Forest.History
public import GIReduce.Auxiliary.SingleExponential.Recursion.Contract

@[expose] public section

/-!
# Ordinary comparisons and translated orbit entries in a single replay

The movement stabilizer acts on the original letters. Its translated
target is fixed before normalization. An entry reserves a strict drop
to the smaller ordinary comparison on the normalized subgroup.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Double

open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest

/-- Only positive-dimensional entries occur in a family.
The payload holds the original data and the indices of the movement. -/
structure OrbitEntry (P : Type 1) where
  task : P → Instance
  parent : P → ℕ
  orbit : P → ℕ
  ht : ∀ p, 2 ≤ orbit p
  small : ∀ p, orbit p * (task p).M ^ 2 ≤ (parent p) ^ 2
  payload : P → Bits
  env : P → ℕ

namespace OrbitEntry

variable {P : Type 1} (a : OrbitEntry P)

abbrev pending (p : P) : Instance :=
  { a.task p with M := Delay.charge (a.parent p) (a.task p).M, hM := Nat.succ_pos _ }

theorem fits (p : P) : 8 * (a.task p).M < (a.pending p).M :=
  Delay.fits (a.ht p) (a.small p)

theorem storage (p : P) : a.parent p < (a.pending p).M ^ 2 :=
  Delay.storage _ (a.task p).hM

theorem saving (p : P) : a.orbit p * (a.pending p).M ^ 16 ≤ (8 * a.parent p) ^ 16 :=
  Delay.saving (a.ht p) (a.task p).hM (a.small p)

abbrev read : Job ⊕ P → Instance := Sum.elim Job.charged a.pending

def space : Job ⊕ P → ℕ := Sum.elim Job.env a.env

abbrev ordinary (j : Job) (x : Frame history j.charged) : Node history a.read :=
  ⟨.inl j,x⟩

abbrev movement (p : P) (x : Frame history (a.pending p)) : Node history a.read :=
  ⟨.inr p,x⟩

variable {j : Job} {p : P} {c : ℕ}

/-- A family uses the same orbit size for every one of its entries. -/
def child {t : ℕ} {ht : 2 ≤ t}
    (x : Frame history j.charged) (y : Frame history (a.pending p))
    (hi : x.size.Inherited y.size) (hp : a.parent p = j.dimension) (ho : a.orbit p = t) :
    (a.ordinary j x).Child c (.same t ht) :=
  ⟨a.movement p y, hi, by
    have h := a.saving p
    rw [hp,ho] at h
    exact h⟩

theorem drop (hle : j.dimension ≤ (a.task p).M) : j.charged.M < (a.pending p).M :=
  (Nat.mul_le_mul_left 8 hle).trans_lt (a.fits p)

end OrbitEntry

end GI.RAM.Auxiliary.SingleExponential.Double
