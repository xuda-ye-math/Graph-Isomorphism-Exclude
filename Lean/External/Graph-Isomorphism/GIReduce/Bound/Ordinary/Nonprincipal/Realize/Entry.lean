module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Solve
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Preparation
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Compressed

@[expose] public section

/-!
# One local equation as an ordinary dialogue

The solver receives the compressed permutation image. Lift its
answer, recover the complete kernel and return the shifted coset in
the original group. Every trace has a short output.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables GI.Vector.Affine.Job

def entryWork (r : Rates) (a : ℕ) :=
  (Perfect.raise (cap a) Seed.orbitPower).plus (work r a)

end GI.Faithful.Ordinary.OrbitSolver

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport GI.Bound GI.Faithful GI.Tables GI.Faithful.Ordinary

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (hs : N.action.Simple)
    (hn : ¬ Principal N.action x.f)
    {j : Internal d} {F : Ordinary.Frame j} {hd : 5 ≤ d} {c : Ordinary.Rules} {r : Rates}
    (hz : N.Bounds (j.single hd).measure) (hm : ∀ O, w.positionCount s O ≤ F.maxLog)
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a)
    (O D : w.Orbit s)

theorem orbitFrame_class : GammaHat d (w.orbitFrame s O hs hn).G :=
  w.orbitPermImage_class s O

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def localOrbitQuery :
    Query (fun u : F.Request c => u.val.Reply) (w.orbitFrame s O hs hn).Raw :=
  OrbitSolver.solve (w.orbitFrame_class s hs hn O)
    (w.orbitFrame_bounds s O hs hn h.order hz)
    (w.orbitDegree s O h.order (hm O)) H T
    (w.orbitFrame_simple s O hs hn) (w.orbitJob_nonprincipal s O hs hn D)

def runOrbitEntry : Query (fun u : F.Request c => u.val.Reply) N.Raw :=
  .charge (w.orbitFee s O hs hn) <|
    (w.localOrbitQuery s hs hn hz hm H T h O D).bind fun z =>
      .done (w.orbitEntry s O hs hn D z)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem runOrbitEntry_eq : (w.runOrbitEntry s hs hn hz hm H T h O D).run f =
    w.orbitEntry s O hs hn D ((w.localOrbitQuery s hs hn hz hm H T h O D).run f) := by
  rw [runOrbitEntry,Query.run,Query.run_bind,Query.run]

theorem runOrbitEntry_log (z : GeneratorCoset N.G)
    (he : (w.runOrbitEntry s hs hn hz hm H T h O D).run f = some z) :
    z.generators.length ≤ Nat.log 2 (Nat.card N.G) := by
  rw [w.runOrbitEntry_eq] at he
  exact w.orbitEntry_log s O hs hn D _ _ he

theorem runOrbitEntry_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (w.runOrbitEntry s hs hn hz hm H T h O D).requests f, u.val.Good (f u)) :
    answers ((w.runOrbitEntry s hs hn hz hm H T h O D).run f) =
      (w.orbitSystem s).table x.target O D := by
  rw [w.runOrbitEntry_eq]
  simp only [runOrbitEntry,Query.requests,Query.requests_bind,List.append_nil] at hf
  exact w.orbitEntry_exact s O hs hn D _ (OrbitSolver.correct _ _ _ _ _ _ _ f ht hp hf)

theorem runOrbitEntry_priced (hp : T.Priced) :
    (w.runOrbitEntry s hs hn hz hm H T h O D).localCost f ≤
      (OrbitSolver.entryWork r a).eval (Scales.mk d).F j.measure ∧
    ((w.runOrbitEntry s hs hn hz hm H T h O D).requests f).length ≤
      (OrbitSolver.calls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := OrbitSolver.priced (w.orbitFrame_class s hs hn O)
    (w.orbitFrame_bounds s O hs hn h.order hz) (w.orbitDegree s O h.order (hm O))
    H T (w.orbitFrame_simple s O hs hn) (w.orbitJob_nonprincipal s O hs hn D) f hp
  simp only [runOrbitEntry,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil]
  refine ⟨?_,hc⟩
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Perfect.raise_eval]
  exact Nat.add_le_add ((w.orbitFee_bound s O hs hn h.order hz).trans
    (Nat.pow_le_pow_left (OrbitSolver.cap_bound a j hd) _)) hw

end GI.Vector.Affine.Job.Seed
