module

public import GIReduce.Bound.Ordinary.Nonprincipal.Coordinates

@[expose] public section

/-!
# One affine equation for each ordered pair of orbit sums

The target in the source quotient is obtained by undoing the chosen
transporter, including its offset. Shift a successful local answer back
to the paired cover and shorten the resulting generator list.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O D : w.Orbit s)

open Transport Dispatch.Result

def orbitAim : (w.orbitSystem s).Component O :=
  (w.orbitSystem s).wanted x.target O (w.orbitSend s O D)

def orbitHits : Set (w.OrbitStab s O) :=
  {g | (w.orbitAffine s O).act 0 g = w.orbitAim s O D}

theorem orbitHits_iff (g : w.OrbitStab s O) :
    g ∈ w.orbitHits s O D ↔ g.val * w.orbitSend s O D ∈ (w.orbitSystem s).table x.target O D := by
  rw [(w.orbitSystem s).shifted x.target x.cocycle (w.orbitSend_spec s O D) g]
  change ((w.orbitSystem s).localLinear O).act g 0 + (w.orbitSystem s).localOffset O g = _ ↔ _
  rw [map_zero,zero_add]
  rfl

theorem orbitHits_image :
    (fun g : w.OrbitStab s O => g.val * w.orbitSend s O D) '' w.orbitHits s O D =
      (w.orbitSystem s).table x.target O D := by
  rw [show w.orbitHits s O D = {g : w.OrbitStab s O |
    g.val * w.orbitSend s O D ∈ (w.orbitSystem s).table x.target O D} from
      Set.ext (w.orbitHits_iff s O D)]
  refine (shifted_hits (w.OrbitStab s O) (w.orbitSend s O D) _).trans
    (Set.inter_eq_self_of_subset_left ?_)
  intro g hg
  rw [mem_rightSet,(w.orbitSystem s).mem_local,RightAction.act_mul,
    show (w.orbitSystem s).labels.act O g = D from hg.1]
  exact ((w.orbitLayer s).action.act_eq_iff _ _ _).mp (w.orbitSend_spec s O D)

structure OrbitCell where
  answer : Option (GeneratorCoset N.G)
  exact : answers answer = (w.orbitSystem s).table x.target O D
  short : ∀ r, answer = some r → r.generators.length ≤ Nat.card P * Nat.card P

def orbitCell (out : Option (GeneratorCoset (w.OrbitStab s O)))
    (ho : answers out = w.orbitHits s O D) : w.OrbitCell s O D := by
  let a := Dispatch.Result.shift (w.OrbitStab s O).subtype (w.orbitSend s O D) out
  have ha : answers a = (w.orbitSystem s).table x.target O D := by
    unfold a
    rw [Dispatch.Result.shift_exact,ho]
    exact w.orbitHits_image s O D
  let r := leaf (extra := 0) a ha
  let b := r.shorten N.π N.points N.faithful N.full
  exact ⟨b.answer,b.correct,fun _ => r.short N.π N.points N.faithful N.full⟩

end GI.Vector.Affine.Job.Seed
