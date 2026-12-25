module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Entry
public import GIReduce.Bound.Ordinary.Nonprincipal.Rows
public import GIReduce.Table.Collect

@[expose] public section

/-!
# Solving the complete matrix of orbit equations

Starting from the numbered orbit layer, visit every ordered pair.
The matrix is exact for every projection through the stated kernel.
Both length bounds and all prices hold before assuming that any
reply is valid. Multiplicities count in full.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables

def area : Monomial := ⟨0,13*6*2⟩
def batchWork (r : Rates) (a : ℕ) := area.product (entryWork r a)
def batchCalls (r : Rates) (a : ℕ) := area.product (calls r a)

end GI.Faithful.Ordinary.OrbitSolver

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport GI.Bound GI.Faithful GI.Tables GI.Faithful.Ordinary
  GI.Abelian.Preliminary GI.Abelian.Types

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (hs : N.action.Simple)
    (hn : ¬ Principal N.action x.f)
    {j : Internal d} {F : Ordinary.Frame j} {hd : 5 ≤ d} {c : Ordinary.Rules} {r : Rates}
    (hz : N.Bounds (j.single hd).measure) (hm : ∀ O, w.positionCount s O ≤ F.maxLog)
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a)

def orbitPairs : List (w.Orbit s × w.Orbit s) := List.finRange _ ×ˢ List.finRange _

theorem orbitPairs_mem (O D : w.Orbit s) : (O,D) ∈ w.orbitPairs s :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

include hs hn hz in
theorem orbitPairs_bound (b : ℕ) :
    (w.orbitPairs s).length ≤ OrbitSolver.area.eval b j.measure := by
  rw [orbitPairs,List.length_product,List.length_finRange,← sq,OrbitSolver.area,
    Monomial.eval,pow_zero,one_mul,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ((w.orbit_count s hs hn).trans
    (hz.dimension.trans (Nat.pow_le_pow_left (j.single_size hd) _))) _

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def orbitPairQuery (z : w.Orbit s × w.Orbit s) :=
  w.runOrbitEntry s hs hn hz hm H T h z.1 z.2

def runOrbitEntries :
    Query (fun u : F.Request c => u.val.Reply) (w.Orbit s → w.Orbit s → N.Raw) :=
  (Collect.fill none (w.orbitPairQuery s hs hn hz hm H T h) (w.orbitPairs s)).bind
    fun g => .done (Function.curry g)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem runOrbitEntries_eq (O D : w.Orbit s) :
    (w.runOrbitEntries s hs hn hz hm H T h).run f O D =
      (w.runOrbitEntry s hs hn hz hm H T h O D).run f := by
  rw [runOrbitEntries,Query.run_bind,Query.run,Function.curry_apply]
  exact Collect.at_index _ _ _ _ (w.orbitPairs_mem s O D)

theorem runOrbitEntries_short (O D : w.Orbit s) (z : GeneratorCoset N.G)
    (he : (w.runOrbitEntries s hs hn hz hm H T h).run f O D = some z) :
    z.generators.length ≤ Nat.card P * Nat.card P := by
  rw [w.runOrbitEntries_eq,w.runOrbitEntry_eq] at he
  exact w.orbitEntry_short s O hs hn D _ _ he

theorem runOrbitEntries_log (O D : w.Orbit s) (z : GeneratorCoset N.G)
    (he : (w.runOrbitEntries s hs hn hz hm H T h).run f O D = some z) :
    z.generators.length ≤ Nat.log 2 (Nat.card N.G) := by
  rw [w.runOrbitEntries_eq] at he
  exact w.runOrbitEntry_log s hs hn hz hm H T h O D f z he

theorem runOrbitEntries_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (w.runOrbitEntries s hs hn hz hm H T h).requests f, u.val.Good (f u))
    {Q : Type} [Group Q] (t : Projection (listGroup s) Q) :
    (w.orbitMatrix s t).Exact ((w.runOrbitEntries s hs hn hz hm H T h).run f) := by
  simp only [runOrbitEntries,Query.requests_bind,Query.requests,List.append_nil,
    Collect.requests] at hf
  intro O D
  rw [w.runOrbitEntries_eq]
  exact w.runOrbitEntry_exact s hs hn hz hm H T h O D f ht hp fun u hu =>
    hf u (List.mem_flatMap.mpr ⟨(O,D),w.orbitPairs_mem s O D,hu⟩)

theorem runOrbitEntries_priced (hp : T.Priced) :
    (w.runOrbitEntries s hs hn hz hm H T h).localCost f ≤
      (OrbitSolver.batchWork r a).eval (Scales.mk d).F j.measure ∧
    ((w.runOrbitEntries s hs hn hz hm H T h).requests f).length ≤
      (OrbitSolver.batchCalls r a).eval (Scales.mk d).P j.measure := by
  simp only [runOrbitEntries,Query.localCost_bind,Query.localCost,Nat.add_zero,Collect.localCost,
    Query.requests_bind,Query.requests,List.append_nil,Collect.requests,OrbitSolver.batchWork,
    OrbitSolver.batchCalls,Monomial.product_eval]
  have hh := fun z : w.Orbit s × w.Orbit s =>
    w.runOrbitEntry_priced s hs hn hz hm H T h z.1 z.2 f hp
  exact ⟨(Query.map_sum_le _ _ _ (fun z _ => (hh z).1)).trans
    (Nat.mul_le_mul_right _ (w.orbitPairs_bound s hs hn hz _)),
    (Query.flatMap_length_le _ _ _ (fun z _ => (hh z).2)).trans
      (Nat.mul_le_mul_right _ (w.orbitPairs_bound s hs hn hz _))⟩

end GI.Vector.Affine.Job.Seed
