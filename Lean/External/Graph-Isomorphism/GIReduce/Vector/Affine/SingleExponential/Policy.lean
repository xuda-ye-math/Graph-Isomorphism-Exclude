module

public import GIReduce.Vector.Affine.SingleExponential.Cells

@[expose] public section

/-!
# Selecting a nonprincipal table

The direct and chart constructions need not return the same ordered
generators. Each construction supplies the whole input table to its
caller, including the shortening bound on the original faithful group.
The ordinary solver chooses one method throughout the dialogue.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.Faithful.Ordinary GI.Vector.Homogeneous.Terminal.Nonprincipal

structure Charts (d : ℕ) where
  power : ℕ
  aut : GI.Simple.ExceptionalAut.{0} d power
  aux : ∀ p [Fact p.Prime], GI.Auxiliary.Solver.{0,0} (ZMod p)

class Policy (d : ℕ) where
  charts : Option (Charts d)

/-- The earlier enumeration algorithm uses direct tables. -/
@[instance_reducible] def Policy.direct (d : ℕ) : Policy d := ⟨none⟩

namespace DirectTables

scoped instance (d : ℕ) : Policy d := Policy.direct d

end DirectTables

@[instance_reducible] def Charts.policy {d : ℕ} (C : Charts d) : Policy d := ⟨some C⟩

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0} p P d} {x : Job M} (w : x.Seed)
    (hs : M.action.Simple) (hn : ¬ Principal M.action x.f)

def Charts.service (C : Charts d) : Service C.power w (w.label 1) :=
  w.singleExponentialService (w.label 1) C.aux C.aut hs hn

variable [method : Policy d]

def selectedTable : Tables.Input M.G :=
  match method.charts with
  | none => (Rows.build w hs hn).table
  | some C => (C.service w hs hn).ordinaryTable

theorem selected_small (hz : M.Bounds n) : M.SmallTable n (w.selectedTable hs hn) := by
  unfold selectedTable
  cases method.charts with
  | none => exact OrbitSolver.direct_size hs hn w hz
  | some C => exact (C.service w hs hn).ordinary_size hs hn hz

theorem selected_good {b : Tables.Answer M.G}
    (hb : (w.selectedTable hs hn).Good (Fintype.card P) b) : x.Good b := by
  revert hb
  unfold selectedTable
  cases method.charts with
  | none => exact (Rows.build w hs hn).exact hs
  | some C => exact (C.service w hs hn).ordinary_good hs

omit method in
theorem Charts.selected (C : Charts d) :
    letI := C.policy
    w.selectedTable hs hn =
      (w.singleExponentialService (w.label 1) C.aux C.aut hs hn).ordinaryTable := rfl

end GI.Vector.Affine.Job.Seed
