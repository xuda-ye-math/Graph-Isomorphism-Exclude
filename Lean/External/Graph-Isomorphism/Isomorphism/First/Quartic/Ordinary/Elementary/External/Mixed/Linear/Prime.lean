module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Input
public import GIMachine.Quartic.Affine.Nonunit.Basis

@[expose] public section

/-!
# Restricting scalars from the prime field to itself

The mixed terminal calls use the one-dimensional field basis with
entry one. Restricting scalars preserves the actual row lists and
their tests, including their order and repetitions.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.Faithful GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module

open Elimination

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (e : Basis (Fin 1) (ZMod p) (ZMod p)) (he : ∀ i, e i = 1)

include he

theorem one_gens : (Coordinates.readBasis e).gens = [1] := by
  rw [Coordinates.readBasis_eq]
  change (List.finRange 1).map e = _
  rw [show List.finRange 1 = [0] from rfl,List.map_cons,List.map_nil,he]

theorem one_tests : (Coordinates.readBasis e).tests = [LinearMap.id] := by
  rw [Coordinates.readBasis_eq]
  change (List.finRange 1).map e.coord = _
  rw [show List.finRange 1 = [0] from rfl,List.map_cons,List.map_nil]
  congr 1
  apply LinearMap.ext
  intro x
  have hd := e.sum_repr x
  change e.repr x 0 = x
  simpa only [Fin.sum_univ_one,he,smul_eq_mul,mul_one] using hd

theorem expand_prime (rs : List V) :
    expandRows (Coordinates.readBasis e).gens rs = rs := by
  rw [one_gens e he]
  induction rs with
  | nil => rfl
  | cons y ys ih =>
    rw [expandRows,List.flatMap_cons,← expandRows,ih]
    simp

theorem tests_prime {n : ℕ} (b : Basis (Fin n) (ZMod p) V) :
    (expanded (Coordinates.readBasis e) (Coordinates.readBasis b)).tests =
      (Coordinates.fromBasis b).tests := by
  rw [Coordinates.readBasis_eq b]
  change ((Coordinates.fromBasis b).tests.flatMap fun c =>
    (Coordinates.readBasis e).tests.map fun t => t.comp (c.restrictScalars (ZMod p))) = _
  rw [one_tests e he]
  induction (Coordinates.fromBasis b).tests with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih]
    rfl

end

structure Request where
  p : ℕ
  [prime : Fact p.Prime]
  e : Basis (Fin 1) (ZMod p) (ZMod p)
  unit : ∀ j, e j = 1
  G : Type
  [group : Group G]
  [eqG : DecidableEq G]
  V : Type
  [add : AddCommGroup V]
  [moduleV : Module (ZMod p) V]
  P : Type
  [finite : Fintype P]
  [eqP : DecidableEq P]
  q : LinearQuestion (ZMod p) G V P
  n : ℕ
  v : P ≃ Fin n
  order : q.points.map v = List.finRange n
  m : ℕ
  u : G →* Perm m
  faithful : Function.Injective u

namespace Request

attribute [instance] prime group eqG add moduleV finite eqP

variable (x : Request)

abbrev c := Coordinates.fromBasis x.q.basis
abbrev act := x.v.permCongrHom.toMonoidHom.comp x.q.faithful.toPerm
abbrev d := Coordinates.readBasis x.e
abbrev a := Coordinates.readBasis x.q.basis

abbrev job : Job where
  p := x.p
  P := x.P
  N := x.q.frame x.d x.a
  n := x.n
  e := x.v
  order := x.order
  request := x.q.task x.d x.a

theorem gens : x.job.N.coords.gens = x.c.gens := by
  change expandRows x.d.gens x.a.gens = _
  rw [expand_prime x.e x.unit, a,Coordinates.readBasis_eq]

theorem tests : x.job.N.coords.tests = x.c.tests :=
  tests_prime x.e x.unit _

theorem source : x.job.request.rs = x.q.source := expand_prime x.e x.unit _
theorem target : x.job.request.ts = x.q.target := expand_prime x.e x.unit _

abbrev images (g : x.G) := x.c.gens.map (x.q.action.act g)

theorem matrix (g : x.G) :
    x.job.rows (x.job.images g) = rows x.c.tests (x.images g) := by
  unfold Solvable.Frame.rows Solvable.Frame.images
  rw [x.gens,x.tests]
  rfl

end Request
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

