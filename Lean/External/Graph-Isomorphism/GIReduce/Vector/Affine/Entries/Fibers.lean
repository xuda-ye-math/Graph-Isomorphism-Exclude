module

public import GIReduce.Vector.Affine.Entries.Charts

@[expose] public section

/-!
# Local fibers represented in permutation coordinates

A fiber records all permissible local actions as a compressed coset
in the chosen permutation representation. The response is exact even
when the original label stabilizer is far larger than its image.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

namespace Chart

variable (C : w.Chart i) (v u : w.system.Component i)

def fiber := C.map '' {g | (w.localAction i).act v g = u}

theorem same {g h : w.labels.stabilizer i} (he : C.map g = C.map h) :
    (w.localAction i).act v g = (w.localAction i).act v h := by
  have hk : g*h⁻¹ ∈ C.map.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have hf := ((w.localAction i).ker_iff_fixed _).mp (C.kernel hk) v
  rw [(w.localAction i).act_mul] at hf
  exact ((w.localAction i).act_eq_iff _ _ _).mpr hf |>.symm

theorem fiber_iff (g : w.labels.stabilizer i) :
    C.map g ∈ C.fiber v u ↔ (w.localAction i).act v g = u :=
  ⟨fun ⟨_,h,he⟩ => (C.same v he.symm).trans h, fun h => ⟨g,h,rfl⟩⟩

structure Reply where
  answer : Option (GeneratorCoset (Perm (Fin C.n)))
  exact : answers answer = C.fiber v u
  short : ∀ z, answer = some z → z.generators.length ≤ C.n ^ 2

def finish (a : Option (GeneratorCoset (Perm (Fin C.n)))) (ha : answers a = C.fiber v u) :
    C.Reply v u := by
  let π := RightAction.ofPerm (MonoidHom.id (Perm (Fin C.n)))
  have hp : Function.Injective π.toPerm := by
    unfold π
    rw [RightAction.toPerm_ofPerm]
    exact fun _ _ he => he
  let r := Dispatch.Result.leaf (extra := 0) a ha
  let b := r.shorten π (List.finRange C.n) hp List.mem_finRange
  refine ⟨b.answer,b.correct,fun z hz => ?_⟩
  simpa only [sq,Nat.card_fin] using r.short π (List.finRange C.n) hp List.mem_finRange hz

def project (a : Option (GeneratorCoset (w.labels.stabilizer i)))
    (ha : answers a = {g | (w.localAction i).act v g = u}) : C.Reply v u :=
  C.finish v u (a.map (GeneratorCoset.project C.map)) (by
    rw [fiber,← ha]
    cases a with
    | none => exact (Set.image_empty _).symm
    | some z => exact z.project_correct _)

end Chart

variable (w i) {a : ℕ} (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
  (hn : ¬ Principal N.action x.f) (ht : w.order i ≤ cap d a)

def regularSolve (v u : w.system.Component i) : (w.regularChart i hs hn).Reply v u := by
  letI := w.componentEq i
  let R := Tables.Bounded.representatives (w.localAction i) v (w.localGens i) (2 * cap d a)
  have hr : R.isSome := by
    apply Option.isSome_iff_ne_none.mpr
    intro hr
    exact (Orbit.overflow _ _ _ hr).not_ge
      ((w.local_bound i hs hn).trans (w.small_aut i h ht))
  exact (w.regularChart i hs hn).project v u
    (Orbit.read (w.localAction i) v (w.localGens i) (R.get hr) u)
      (Orbit.read_exact _ _ _ _ _ (w.localGens_eq i)
        (Tables.Bounded.representatives_valid (Option.some_get hr).symm).2)

end GI.Vector.Affine.Job.Seed
