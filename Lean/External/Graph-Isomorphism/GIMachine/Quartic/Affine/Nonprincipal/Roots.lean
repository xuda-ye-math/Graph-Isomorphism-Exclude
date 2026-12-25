module

public import GIMachine.Quartic.Affine.Seed.Input
public import GIMachine.First.Affine.Chart.Seed.Order
public import GIMachine.First.Affine.Chart.Number.Order
public import GIReduce.Vector.Affine.Entries.Charts

@[expose] public section

/-!
# Ordered representatives for a lifted affine factor

The regular traversal runs on the listed lift. After projection its
ordered representatives coincide with the factor numbering used in
the regular permutation chart. The capped traversal detects overflow.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed.Regular

open GI.Faithful GI.Vector.Affine GI.Tables.Fixed
open GI.RAM.First.Affine.Chart.Seed

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} (w : x.Seed) (i : w.Index)

abbrev action := (Numbering.regular (w.image i)).comap (w.projection i)

def roots : List (w.lift i) :=
  letI := w.imageEq i
  Sift.stages (action w i) 1 (w.liftedGenerators i) (w.order i)

theorem projects :
    (roots w i).map (w.projection i) = List.ofFn (w.enumerate i).symm := by
  let := w.imageEq i
  change (Sift.stages (action w i) 1 (w.liftedGenerators i) (w.order i)).map
    (w.projection i) = _
  rw [action, Sift.stages_map]
  exact GI.RAM.First.Affine.Chart.Number.elements_order _ _ (w.imageGenerators_eq i)
    (w.exact_order i).symm

theorem size : (roots w i).length = w.order i := by
  have he := congrArg List.length (projects w i)
  rwa [List.length_map,List.length_ofFn] at he

def entry (j : Fin (w.order i)) : w.lift i :=
  (roots w i).get (j.cast (size w i).symm)

theorem project_entry (j : Fin (w.order i)) :
    w.projection i (entry w i j) = (w.enumerate i).symm j := by
  have hi : j.val < ((roots w i).map (w.projection i)).length := by
    rw [List.length_map,size]
    exact j.isLt
  have he := List.getElem_of_eq (projects w i) hi
  rw [List.getElem_map,List.getElem_ofFn] at he
  exact he

def bounded (b : ℕ) : List (w.lift i) :=
  letI := w.imageEq i
  limited (action w i) 1 (w.liftedGenerators i) b b

theorem enough (b : ℕ) : (bounded w i b).length ≠ 0 ↔ w.order i ≤ b := by
  let := w.imageEq i
  change (limited (action w i) 1 (w.liftedGenerators i) b b).length ≠ 0 ↔ _
  rw [limited_ne, ← List.length_map (w.projection i), action,
    Sift.stages_map, w.exact_order]
  exact (regular_size _ _ (w.imageGenerators_eq i)).1

theorem bounded_size (b : ℕ) (h : w.order i ≤ b) :
    (bounded w i b).length = w.order i := by
  let := w.imageEq i
  have he := (limited_ne (action w i) 1 (w.liftedGenerators i) b b).mp
    ((enough w i b).mpr h)
  change (limited (action w i) 1 (w.liftedGenerators i) b b).length = _
  rw [limited_eq _ _ _ _ _ he, ← List.length_map (w.projection i),action,
    Sift.stages_map,w.exact_order]
  have hs := regular_size (w.imageGenerators i) b (w.imageGenerators_eq i)
  exact hs.2 (hs.1.mpr ((w.exact_order i).symm.le.trans h))

omit [DecidableEq P] in
theorem same (u : M.G →* Perm m) (hu : Function.Injective u) (g r : w.lift i) :
    u g.val * (u r.val)⁻¹ ∈ listGroup (w.lower.gens.map u) ↔
      (action w i).act 1 g = (action w i).act 1 r := by
  rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem hu,w.lower.generated]
  change g.val * r.val⁻¹ ∈ w.B ↔ 1 * w.projection i g = 1 * w.projection i r
  rw [one_mul,one_mul,← Subtype.val_inj,← div_eq_mul_inv]
  change g.val / r.val ∈ w.B ↔ QuotientGroup.mk' w.B g.val = QuotientGroup.mk' w.B r.val
  exact QuotientGroup.eq_iff_div_mem.symm

def hit (g : w.labels.stabilizer i) (j k : Fin (w.order i)) : Prop :=
  g.val * (entry w i j).val * g.val⁻¹ / (entry w i k).val ∈ w.B

theorem hit_iff (g : w.labels.stabilizer i) (j k : Fin (w.order i)) :
    hit w i g j k ↔ w.smallEmbedding i (w.conjugation i g) j = k := by
  change _ ↔ (w.enumerate i).permCongr (w.conjugation i g).toEquiv j = k
  rw [Equiv.permCongr_apply,← Equiv.eq_symm_apply,← project_entry w i j,
    ← project_entry w i k,← Subtype.val_inj]
  change _ ↔ w.q g.val * w.q (entry w i j).val * (w.q g.val)⁻¹ = w.q (entry w i k).val
  rw [← map_inv,← map_mul,← map_mul]
  unfold hit Job.Seed.q
  exact QuotientGroup.eq_iff_div_mem.symm

end GI.RAM.First.Quartic.Inflation.Affine.Seed.Regular
