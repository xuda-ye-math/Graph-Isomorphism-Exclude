module

public import GIReduce.Vector.Affine.Entries.Orbit
public import GIReduce.Vector.Affine.Factors.Coordinates

@[expose] public section

/-!
# Lifting a local transporter to a complete table entry

We first solve for an element fixing the source label, then multiply by
a chosen element taking that label to the destination. The resulting
coset is compressed on the original faithful permutation domain.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Dispatch.Result

variable [DecidableEq P] (i j : w.Index)

def aim : w.system.Component i := w.system.wanted x.target i (w.send i j)

def hits : Set (w.labels.stabilizer i) :=
  {g | (w.localAction i).act 0 g = w.aim i j}

theorem hits_iff (g : w.labels.stabilizer i) :
    g ∈ w.hits i j ↔ g.val * w.send i j ∈ w.system.table x.target i j := by
  rw [w.system.shifted x.target x.cocycle (w.send_spec i j) g]
  change (w.system.localLinear i).act g 0 + w.system.localOffset i g = _ ↔ _
  rw [map_zero,zero_add]
  rfl

theorem hits_image :
    (fun g : w.labels.stabilizer i => g.val * w.send i j) '' w.hits i j =
      w.system.table x.target i j := by
  rw [show w.hits i j = {g : w.labels.stabilizer i |
    g.val * w.send i j ∈ w.system.table x.target i j} from Set.ext (w.hits_iff i j)]
  refine (shifted_hits (w.labels.stabilizer i) (w.send i j) _).trans (Set.inter_eq_self_of_subset_left ?_)
  intro g hg
  rw [mem_rightSet,w.labels.mem_stabilizer,w.labels.act_mul,show w.labels.act i g = j from hg.1]
  exact (w.labels.act_eq_iff _ _ _).mp (w.send_spec i j)

structure Cell where
  answer : Option (GeneratorCoset N.G)
  exact : answers answer = w.system.table x.target i j
  short : ∀ r, answer = some r → r.generators.length ≤ Nat.card P * Nat.card P

def cell (out : Option (GeneratorCoset (w.labels.stabilizer i)))
    (ho : answers out = w.hits i j) : w.Cell i j := by
  let a := Dispatch.Result.shift (w.labels.stabilizer i).subtype (w.send i j) out
  have ha : answers a = w.system.table x.target i j := by
    unfold a
    rw [Dispatch.Result.shift_exact,ho]
    exact w.hits_image i j
  let r := leaf (extra := 0) a ha
  let b := r.shorten N.π N.points N.faithful N.full
  exact ⟨b.answer,b.correct,fun _ => r.short N.π N.points N.faithful N.full⟩

end GI.Vector.Affine.Job.Seed
