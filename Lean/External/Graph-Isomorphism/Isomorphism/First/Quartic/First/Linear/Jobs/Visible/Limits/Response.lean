module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Input

@[expose] public section

/-!
# The common upper bound for returned cosets

The vector and attachment codecs use the same permutation degree.
Charts use their own degree and compact the answer after the final
local step. Only the degree and a quadratic bound for the generator
list enter the size argument.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible.Limits

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

open Regular.Comparison (power_poly)

def coset (s : ℕ) := 1 + (Payload.listBound s + Payload.permBound s)

theorem coset_poly : Poly coset := by
  have sq := power_poly 2
  have next := Poly.input.add (Poly.const 1)
  have p : Poly Payload.permBound := next.add (Poly.input.mul next)
  have l : Poly Payload.listBound := (sq.add (Poly.const 1)).add (sq.mul p)
  exact (Poly.const 1).add (l.add p)

theorem coset_mono {m n : ℕ} (h : m ≤ n) : coset m ≤ coset n := by
  have p : Payload.permBound m ≤ Payload.permBound n :=
    Nat.add_le_add (Nat.succ_le_succ h) (Nat.mul_le_mul h (Nat.succ_le_succ h))
  have sq := Nat.pow_le_pow_left h 2
  have l : Payload.listBound m ≤ Payload.listBound n :=
    Nat.add_le_add (Nat.succ_le_succ sq) (Nat.mul_le_mul sq p)
  exact Nat.add_le_add_left (Nat.add_le_add l p) 1

def output (u v n : ℕ) := coset (n^u) + coset ((n^v)^8)

theorem output_poly (u v : ℕ) : Poly (output u v) :=
  (coset_poly.comp (power_poly u)).add (coset_poly.comp ((power_poly 8).comp (power_poly v)))

variable {u v : ℕ}

theorem vector_size (q : Jobs.Transport.Query) (hq : Jobs.Transport.Fits q (N^u))
    (r : q.N.Raw) (small : Tables.Compact q.n r) :
    (vectorReply q.N r).length ≤ output u v N :=
  (response_length (cover q.N) r small).trans
    ((coset_mono hq.degree).trans (Nat.le_add_right _ _))

theorem child_size (q : Jobs.Transport.Query) (hq : Jobs.Transport.Fits q (N^u))
    (r : q.N.Raw) (small : ∀ x, r = some x → x.generators.length ≤ Nat.card q.P * Nat.card q.P) :
    (vectorReply q.N r).length ≤ output u v N :=
  (vectorReply_length q.N ⟨r,small⟩).trans
    ((coset_mono hq.degree).trans (Nat.le_add_right _ _))

theorem chart_size (q : ChartRAM.Query) (hq : ChartRAM.Fits q ((N^v)^8))
    (r : q.r.Reply) (small : Tables.Compact q.n r) :
    (chartReply q.C r).length ≤ output u v N :=
  (response_length q.cover r small).trans
    ((coset_mono hq.degree).trans (Nat.le_add_left _ _))

def Short (bound : ℕ) (z : a.X.Job) :=
  ((packetAt z).output ((a.P.execute (.inr z)).run a.f)).length ≤ bound

end GI.Quartic.Large.Linear.Jobs.Visible.Limits

