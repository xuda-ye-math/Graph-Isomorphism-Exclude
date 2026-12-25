module

public import GIReduce.Bound.Ordinary.Nonprincipal.Fragment
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Fragments

@[expose] public section

/-!
# The perfect case of a pending equation

The interval check uses the two actual generator lists and sifting.
A recursive address is required only on a certified interval. The
false branch is total and makes no recursive request.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables

def equationWork (r : Rates) (a : ℕ) :=
  (Monomial.mk 0 (3+r.operation)).plus (combinedWork r a)

end GI.Faithful.Ordinary.OrbitSolver

namespace GI.Faithful.Ordinary.Frame.Equation

open GI.Bound GI.Tables GI.Vector.Affine GI.Faithful.Ordinary.Elementary GI.Tasks
open scoped IsMulCommutative GI.Faithful.Layer.Slice

universe n i

variable {d k a : ℕ} {j u : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {R : Ordinary.Frame u} {C c : Rules} {r : Rates}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {z : 𝔅.Node}
    (x : F.Equation hd k)
    (w : x.source.request.task.leaf.job.Seed)
    (hn : ¬ Principal x.source.request.task.leaf.frame.action x.source.request.task.leaf.job.f)
    (he : F.Exact) (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (L : R.Bridge F C c)
    (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)

def intervalTest : Decidable x.Inside :=
  decidable_of_iff _ (and_congr
    ((F.partSlice (some false)).included_iff x.source.lower)
    (x.source.upper.included_iff F.leftover))

def intervalFee (r : Rates) :=
  ((F.partSlice (some false)).gens.length + x.source.upper.gens.length) * j.measure^r.operation

theorem intervalFee_bound (r : Rates) : x.intervalFee r ≤ j.measure^(3+r.operation) := by
  have hm := (by decide : 2 ≤ 16).trans j.min_measure
  have h₁ : (F.partSlice (some false)).gens.length ≤ j.degree^2 :=
    (F.partSlice (some false)).length
  have h₂ : x.source.upper.gens.length ≤ j.degree^2 := x.source.upper.length
  have hd := Nat.pow_le_pow_left j.degree_le_measure 2
  exact Size.mul (Size.add hm (h₁.trans hd) (h₂.trans hd)) le_rfl

abbrev SeedPorts (𝔅 : GI.Tasks.Branch.{n,i,0}) (z : 𝔅.Node) :=
  x.Inside → x.source.request.task.OrbitPorts F w hn 𝔅 z

variable (A : x.SeedPorts w hn 𝔅 z) (ht : T.Correct) (hp : T.Priced)

def seedBody :
    GI.Tasks.Branch.Fragment go x.Reply x.Good x.Inside 0 x.mass
      ((OrbitSolver.combinedWork r a).eval (Scales.mk d).F j.measure)
      ((OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure) :=
  letI := x.intervalTest
  if hx : x.Inside then
    x.source.request.task.orbitFragment F w hn x.live x.source.inside he H T h L go
      (A hx) ht hp le_rfl le_rfl x.Inside
  else
    GI.Tasks.Branch.Fragment.terminal go (.done none)
      (fun _ h => (hx h).elim) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)

def seedFragment :
    GI.Tasks.Branch.Fragment go x.Reply x.Good x.Inside 0 x.mass
      ((OrbitSolver.equationWork r a).eval (Scales.mk d).F j.measure)
      ((OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure) :=
  ((x.seedBody w hn he H T h L go A ht hp).charge (x.intervalFee r)).price
    (by
      apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
        ((by decide : 2 ≤ 16).trans j.min_measure))
      refine Nat.add_le_add_right ?_ _
      rw [Monomial.eval,pow_zero,one_mul]
      exact x.intervalFee_bound r) le_rfl

abbrev AllSeedPorts (𝔅 : GI.Tasks.Branch.{n,i,0}) (z : 𝔅.Node) :=
  ∀ (w : x.source.request.task.leaf.job.Seed)
    (hn : ¬ Principal x.source.request.task.leaf.frame.action x.source.request.task.leaf.job.f),
    x.SeedPorts w hn 𝔅 z

abbrev Part (work calls : ℕ) :=
  GI.Tasks.Branch.Fragment go x.Reply x.Good x.Inside 0 x.mass work calls

def resolveShape {work calls : ℕ} (P : x.AllSeedPorts 𝔅 z)
    (hw : (OrbitSolver.equationWork r a).eval (Scales.mk d).F j.measure ≤ work)
    (hc : (OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure ≤ calls)
    (linear : ∀ v, x.source.request.task.leaf.job.origin = some v →
      v ≠ 0 → x.source.request.task.leaf.job.target + v ≠ 0 → x.Part go work calls) :
    x.Part go work calls :=
  match x.shape with
  | .linear v hv =>
    let ht := x.linear v hv
    linear v hv ht.1 ht.2.1
  | .perfect w hn =>
    (x.seedFragment w hn he H T h L go (P w hn) ht hp).price hw hc

end GI.Faithful.Ordinary.Frame.Equation
