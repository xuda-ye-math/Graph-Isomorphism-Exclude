module

public import GIReduce.Bound.Ordinary.Elementary.Quotient

@[expose] public section

/-!
# Full nonprincipal cells on the original group

A local computation in a permutation chart returns a coset in
that chart. Each successful coset already lies inside the local
image. Paired sifting therefore lifts the whole coset, including
its kernel, without a further intersection. Shifting to the target
label and shortening give entries in the original cover.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed} {i : w.Index}

namespace Chart

variable (C : w.Chart i)

def lifts : Lifts C.map (listGroup (w.localGens i)) :=
  Lifts.compute (N.numbered.toPerm.comp (w.labels.stabilizer i).subtype) (MonoidHom.id _)
    (N.numberedDomain.faithful.comp (w.labels.stabilizer i).subtype_injective)
    Function.injective_id C.map (w.localGens i)

def pull {v u : w.system.Component i} (r : C.Reply v u) := C.lifts.pullAnswer 1 r.answer

theorem pull_exact {v u : w.system.Component i} (r : C.Reply v u) :
    answers (C.pull r) = {g | (w.localAction i).act v g = u} := by
  let top := RightSet (listGroup (w.localGens i)) (1 : w.labels.stabilizer i)
  have ht : top = Set.univ := by
    ext g
    rw [show top = _ from rfl,mem_rightSet,w.localGens_eq]
    exact iff_of_true (Subgroup.mem_top _) trivial
  have hs : answers r.answer ⊆ C.map '' top := by
    rw [r.exact,ht]
    exact Set.image_mono (Set.subset_univ _)
  have he := C.lifts.pullAnswer_exact 1 r.answer hs
  change answers (C.pull r) = top ∩ C.map ⁻¹' answers r.answer at he
  rw [he,ht,Set.univ_inter,r.exact]
  exact Set.ext (C.fiber_iff v u)

end Chart

namespace Service

variable (L : Service a w i) (j : w.Index)

def cell : w.Cell i j :=
  let r := L.run 0 (w.aim i j)
  w.cell i j (L.chart.pull r) (L.chart.pull_exact r)

end Service
end GI.Vector.Affine.Job.Seed
