module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Zero
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Scale

@[expose] public section

/-!
# Reserving the expensive handler for nonzero vectors

The live predicate removes exactly the comparisons with a vanishing
vector. Every probe is live and recursive vector jobs already carry
both nonvanishing proofs. The predicate is used to restrict correctness
proofs, while the gate computes the actual branch from its input.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible

open GI.RAM GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k n : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

def live : (extraJobs R t e hd k).Job → Prop
  | .inl (.inl z) =>
    match z.data.question with
    | .compare _ x y => ¬(x = 0 ∨ y = 0)
    | _ => True
  | _ => True

variable (a : Invocation U) (m : ℕ) (code : Kind → Block)

def ActiveCases (fee : ℕ) : Prop :=
  Cases a.I a.P a.f m code (fun z => a.reached z ∧ live z) fee

theorem with_gate (hn : a.credit ≤ n) {fee charge : ℕ}
    (cost : ∀ q : Jobs.Transport.Query, Jobs.Transport.Fits q (n ^ vectorPower t e) →
      Jobs.Transport.gate.work q + 5 ≤ charge)
    (run : ActiveCases a m code fee) :
    Cases a.I a.P a.f m (guarded m code) a.reached (fee + charge) := by
  unfold ActiveCases at run
  constructor
  · intro L i x y path _ hz
    have pay := cost _ (comparison_fits a hn L i x y path)
    by_cases h : x = 0 ∨ y = 0
    · exact comparison_zero a.I a.P a.f m code L i x y path h (pay.trans (Nat.le_add_left _ _))
    · exact resume (comparison L i x y) rfl (comparison_word L i x y path) h
        (run.compare L i x y path ⟨hz,h⟩) (by omega)
  · intro L i path _ hz
    have pay := cost _ (probe_fits a hn L i path)
    exact resume (probe L i) rfl (probe_word L i path) (probe_live L i)
      (run.probe L i path ⟨hz,trivial⟩) (by omega)
  · intro L b y hy path _ hz
    exact other (by intro h; cases h)
      ((run.preliminary L b y hy path ⟨hz,trivial⟩).mono (Nat.le_add_right _ _))
  · intro z _ hz
    exact other (by intro h; cases h) ((run.orbit z ⟨hz,trivial⟩).mono (Nat.le_add_right _ _))
  · intro z _ hz
    have pay := cost _ (recursive_fits a hn z)
    exact resume (recursive z) rfl (recursive_word (hd := hd) (k := k) z) (recursive_live z)
      (run.vector z ⟨hz,trivial⟩) (by omega)
  · intro z _ hz
    exact other (by intro h; cases h)
      ((run.attachment z ⟨hz,trivial⟩).mono (Nat.le_add_right _ _))

theorem fixed_price (t : Raised.Plan) (e : ℕ) :
    ∃ A b : ℕ, ∀ {d k : ℕ} {hd : 5 ≤ d} {U : Installation t e hd k}
      (a : Invocation U) (m : ℕ) (code : Kind → Block) (C r n : ℕ), a.credit ≤ n →
      ActiveCases a m code (C * n^r) →
      Cases a.I a.P a.f m (guarded m code) a.reached ((C + A) * n^(max r b)) := by
  obtain ⟨A,b,pay⟩ := uniform_price t e
  refine ⟨A,b,?_⟩
  intro d k hd U a m code C r n hn h
  have large : 0 < n := (by decide : 0 < 2).trans_le (a.two hn)
  have run := with_gate a m code hn (charge := A * n^b) (fun _ => pay n _ (a.two hn)) h
  have le : C * n^r + A * n^b ≤ (C+A) * n^(max r b) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left C (Nat.pow_le_pow_right large (le_max_left _ _)))
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_right large (le_max_right _ _)))
  exact ⟨fun L i x y path hr => (run.compare L i x y path hr).mono le,
    fun L i path hr => (run.probe L i path hr).mono le,
    fun L z y hy path hr => (run.preliminary L z y hy path hr).mono le,
    fun z hr => (run.orbit z hr).mono le,fun z hr => (run.vector z hr).mono le,
    fun z hr => (run.attachment z hr).mono le⟩

end GI.Quartic.Large.Linear.Jobs.Visible
