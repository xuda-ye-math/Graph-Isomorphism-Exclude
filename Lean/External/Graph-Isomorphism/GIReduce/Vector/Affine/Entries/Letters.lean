module

public import GIReduce.Vector.Affine.Entries.Fibers

@[expose] public section

/-!
# Lifting the natural alternating group

The lifted simple factor realizes every even permutation. Sifting
the graph of its recognized projection computes one preimage in
the original label stabilizer for each even permutation.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

namespace Natural

variable (t : w.Natural i)

def natural : w.lift i →* Alt t.n := t.model.toMonoidHom.comp (w.projection i)

omit [DecidableEq P] in
theorem natural_onto : Function.Surjective t.natural :=
  t.model.surjective.comp (w.projection_onto i)

def pairs := (w.liftedGenerators i).map (fun g => (g,t.natural g))

theorem pairs_eq : listGroup t.pairs = equalPairs t.natural (MonoidHom.id _) :=
  Recognition.graph_generates _ _ (w.liftedGenerators_eq i)

def evenLift (u : Alt t.n) : w.lift i :=
  Paired.lift (N.domain.restrict (w.lift i)).ρ (RightAction.ofPerm (Alt t.n).subtype)
    N.domain.points (List.finRange t.n) t.pairs u

theorem evenLift_exact (u : Alt t.n) : t.natural (t.evenLift u) = u :=
  Paired.lift_correct (N.domain.restrict (w.lift i)).ρ
    (RightAction.ofPerm (Alt t.n).subtype) N.domain.points (List.finRange t.n) N.domain.covers
    List.mem_finRange (N.domain.restrict (w.lift i)).faithful
    (by rw [RightAction.toPerm_ofPerm]; exact (Alt t.n).subtype_injective)
    _ t.pairs_eq u (t.natural_onto u)

def generators := (w.liftedGenerators i).map t.natural

theorem generated : listGroup t.generators = ⊤ := by
  rw [generators,listGroup_map,w.liftedGenerators_eq,
    Subgroup.map_top_of_surjective _ t.natural_onto]

theorem generator_length : t.generators.length ≤ Fintype.card P ^ 2 := by
  simpa only [generators,liftedGenerators,asMembers,List.length_map,List.length_attach] using
    w.factorGens_length i

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def attach (w : x.Seed) (i : w.Index) : w.lift i →* w.labels.stabilizer i :=
  inclusion ((w.upper_le i).trans (w.system.in_local hs x.cocycle (noFixed hs w.active) hn i))

theorem on_inner (g : w.lift i) : (t.chart hs hn).map (attach hs hn w i g) = (t.natural g).val := by
  have he : w.conjugation i (attach hs hn w i g) = MulAut.conj (w.projection i g) := by
    apply MulEquiv.ext
    intro b
    apply Subtype.ext
    rfl
  change t.letters (w.conjugation i _) = _
  rw [he,t.letters_inner]
  rfl

def liftEven (u : Alt t.n) : w.labels.stabilizer i := attach hs hn w i (t.evenLift u)

theorem even_image (u : Alt t.n) : (t.chart hs hn).map (t.liftEven hs hn u) = u.val := by
  rw [liftEven,t.on_inner,t.evenLift_exact]

end Natural
end GI.Vector.Affine.Job.Seed
