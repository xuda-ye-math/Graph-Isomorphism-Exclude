module

public import GIMachine.Quartic.Affine.Induced.Numbered
public import GIMachine.First.Affine.Chart.Letters.Frame
public import GIReduce.Vector.Affine.Entries.Charts

@[expose] public section

/-!
# The ordered cover for the large affine factor

The search runs on the original point list. Passing to the preimage of
one factor changes neither the permutation numbering nor the order of
the generating and kernel lists. A loop at this factor induces an
automorphism by ordinary conjugation on the preimage.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Affine.Chart

namespace Recognition

open GI.FiniteAlgebra.Transport

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    {x : Job M} (w : x.Seed) (i : w.Index) (hc : w.Large i)

abbrev frame : Letters.Frame where
  s := Fintype.card P
  d := d
  A := w.lift i
  T := w.image i
  eqT := w.imageEq i
  p := w.presentation i hc
  hit := (w.presentation i hc).search.hit

theorem generators (v : Descent.View M u) :
    (Codec.permutation m).list.put ((w.factorGens i).map u) =
      (Codec.permutation (Fintype.card P)).list.put
        ((frame w i hc).p.gens.map (frame w i hc).act) := by
  have eq := v.size
  subst m
  rw [← v.numbered_eq]
  apply congrArg (Codec.permutation _).list.put
  change _ = (w.liftedGenerators i).map (fun g => M.numbered.toPerm g.val)
  rw [Job.Seed.liftedGenerators,asMembers,List.map_map]
  exact (List.attach_map_val (l := w.factorGens i) (f := M.numbered.toPerm)).symm

theorem kernel (v : Descent.View M u) :
    (Codec.permutation m).list.put (w.lower.gens.map u) =
      (Codec.permutation (Fintype.card P)).list.put
        ((frame w i hc).p.low.map (frame w i hc).act) := by
  have eq := v.size
  subst m
  rw [← v.numbered_eq]
  apply congrArg (Codec.permutation _).list.put
  change _ = (w.lowList i).map (fun g => M.numbered.toPerm g.val)
  rw [Job.Seed.lowList,asMembers,List.map_map,List.map_map]
  exact (List.attach_map_val (l := w.lower.gens) (f := M.numbered.toPerm)).symm

theorem table (v : Descent.View M u) (g : M.G) :
    (Codec.permutation m).put (u g) =
      (Codec.permutation (Fintype.card P)).put (M.numbered.toPerm g) := by
  have eq := v.size
  subst m
  rw [v.numbered_eq]

variable (g : w.labels.stabilizer i) (t : w.lift i)

def turn : w.lift i :=
  ⟨g.val * t.val * g.val⁻¹,by
    change w.q _ ∈ w.image i
    rw [map_mul,map_mul,map_inv]
    exact (w.conjugation i g (w.projection i t)).property⟩

theorem turn_project : (frame w i hc).π (turn w i g t) =
    w.conjugation i g ((frame w i hc).π t) := by
  apply Subtype.ext
  change w.q (g.val * t.val * g.val⁻¹) = w.q g.val * w.q t.val * (w.q g.val)⁻¹
  rw [map_mul,map_mul,map_inv]

theorem turn_act : (frame w i hc).act (turn w i g t) =
    M.numbered.toPerm g.val * (frame w i hc).act t * (M.numbered.toPerm g.val)⁻¹ := by
  change M.numbered.toPerm (g.val * t.val * g.val⁻¹) =
    M.numbered.toPerm g.val * M.numbered.toPerm t.val * (M.numbered.toPerm g.val)⁻¹
  rw [map_mul,map_mul,map_inv]

end Recognition

end GI.RAM.First.Quartic.Inflation.Affine.Seed
