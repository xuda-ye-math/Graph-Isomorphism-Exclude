module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Reduced.Billing
public import Isomorphism.Quartic.Model.Reduced.Independent

@[expose] public section

/-!
# Compiling the three auxiliary programs

A single program serves each tag, including all input degrees and all
visits of that kind. The six logical cases enter through exactly three
tags. This construction only uses scripts of reached, live jobs.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs

variable (main : GI.CFSG.Factors)

def ScriptFor (i : Kind) : Prop :=
  ∃ ok : Layers.Source → Prop, Visible.Plays ok ∧
    ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (z : a.X.Job),
      a.reached z → Visible.live z → (packetAt z).kind = i →
      Visible.Displays a.P a.f z (a.auxStep z) ok

def TracePrice : Prop :=
  ∃ A b : ℕ, ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → ∀ z : a.X.Job, a.reached z → Visible.live z →
      Visible.Within a.P a.f z (a.auxStep z) (A * N^b)

private theorem by_job {d : ℕ} {hd : 5 ≤ d} (a : Invocation (installedAt main d hd))
    {m fee : ℕ} {code : Kind → Block}
    (h : ∀ z : a.X.Job, a.reached z ∧ Visible.live z →
      Visible.Runs a.P a.f m z code (a.auxStep z) fee) :
    Visible.ActiveCases a m code fee := by
  constructor
  · intro L i x y p z hz
    exact h z hz
  · intro L i p z hz
    exact h z hz
  · intro L b y hy p z hz
    exact h z hz
  · intro o z hz
    exact h z hz
  · intro v z hz
    exact h z hz
  · intro u z hz
    exact h z hz

private def together (f : Kind → ℕ) := f .vector + f .chart + f .attachment

private theorem component_le (f : Kind → ℕ) (i : Kind) : f i ≤ together f := by
  unfold together
  cases i <;> omega

private theorem common_fee (r : Kind → Routine) :
    ∃ C k : ℕ, ∀ i N, 1 ≤ N → (r i).fee N ≤ C * N^k := by
  refine ⟨together (fun i => (r i).A),together (fun i => (r i).b),?_⟩
  intro i N hN
  exact Nat.mul_le_mul (component_le (fun j => (r j).A) i)
    (Nat.pow_le_pow_right hN (component_le (fun j => (r j).b) i))

theorem auxiliary_of_scripts (cost : TracePrice main) (vector : ScriptFor main .vector)
    (chart : ScriptFor main .chart) (attachment : ScriptFor main .attachment) :
    AuxiliaryBlocksExist main := by
  have scripts : ∀ i, ScriptFor main i := by
    rintro (_|_|_)
    · exact vector
    · exact chart
    · exact attachment
  obtain ⟨A,b,pay⟩ := cost
  let good := fun i => Classical.choose (scripts i)
  have prog : ∀ i, ∃ r, Visible.Compiled (good i) GI.Enumeration.Table.reserve r :=
    fun i => Visible.compile (Visible.Plays.next (Classical.choose_spec (scripts i)).1) _
  let r := fun i => Classical.choose (prog i)
  obtain ⟨C,k,h⟩ := common_fee (fun i => (r i).rescale A b)
  refine ⟨fun i => (r i).code,C,k,?_⟩
  intro d hd a N hn
  apply by_job main a
  intro z hz
  let i := (packetAt z).kind
  have shown : Visible.Displays a.P a.f z (a.auxStep z) (good i) :=
    (Classical.choose_spec (scripts i)).2 d hd a z hz.1 hz.2 rfl
  have runs : Visible.Compiled (good i) GI.Enumeration.Table.reserve (r i) := Classical.choose_spec (prog i)
  have run := Visible.Compiled.run (code := fun j => (r j).code) runs shown rfl (pay d hd a N hn z hz.1 hz.2)
  exact run.increase (h i N ((by decide : 1 ≤ 2).trans (a.two hn)))

theorem tracePrice_of_lengths {V C : ℕ → ℕ} (hv : Formula.Poly V) (hc : Formula.Poly C)
    (input : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ z : a.X.Job, a.reached z → Visible.live z → (packetAt z).word.length ≤ V N)
    (output : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ v : a.X.Job,
        ((packetAt v).output ((a.P.execute (.inr v)).run a.f)).length ≤ C N) :
    TracePrice main := by
  obtain ⟨A,b,h⟩ := auxiliary_price hv hc
  exact ⟨A,b,fun d hd a N hn z hz hL =>
    h main d hd a N hn z hz (input d hd a N hn z hz hL) (output d hd a N hn)⟩

end GI.Quartic.Model.Reduced.Installed
