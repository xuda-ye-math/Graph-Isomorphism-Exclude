module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Matrices
public import GIReduce.Bound.Solvable.Affine

@[expose] public section

/-!
# Realizing the solvable leaf on the original permutation domain

The equivalence of point orders fixes the numbering throughout the
subgroup computation. Shifting the resulting coset on the right then
recovers the very list of generators used by the singleton algorithm.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.Faithful GI.Faithful.Layer
open scoped IsMulCommutative GI.Faithful.Layer.Slice

abbrev Solver : Prop := ∀ {α : Type} {Γ : Context α} {X : α → Job},
  Input Γ X → Word Γ (fun a => reply (X a).act (X a).solve.answer)

theorem pair_order (n : ℕ) : (Layer.pairs n).map finSumFinEquiv = List.finRange (n+n) := by
  rw [← List.ofFn_id (n+n), List.ofFn_add]
  simp only [Layer.pairs,List.map_append,List.map_map,Function.comp_def,
             finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,List.ofFn_eq_map,id_eq]
  rfl

section

variable {d : ℕ} (t : TopQuestion d) (B U : Layer.Slice t.J)
    (hs : SolvableSection B.group U.group) [v : B.VectorLayer U]
    {i : Fin t.q} {a : GeneratorCoset (Affine.Pair t)}
    (e : Site (t.quotient B) (B.passage U v.strict.le) i a)

def problem : Job :=
  let := ChiefStep.section_normal (B := B.group) (U := U.group)
  { p := B.characteristic U
    P := Layer.Pair t.points
    N := Site.frame t.pairDomain e (B.factor U) hs (B.chart U)
    n := t.points+t.points
    e := finSumFinEquiv
    order := pair_order t.points
    x := Site.job t.pairDomain e (B.factor U) hs (B.kernel U v.strict.le) (B.chart U) }

theorem numbered : (problem t B U hs e).act = Affine.numbered t a := by
  let K := listGroup a.generators
  have h : t.pairDomain.ρ.toPerm =
      (Equiv.Perm.sumCongrHom _ _).comp (t.faithful.prodMap t.faithful) :=
    RightAction.toPerm_ofPerm _
  change (finSumFinEquiv.permCongrHom.toMonoidHom.comp (t.pairDomain.ρ.toPerm.comp K.subtype)) = _
  rw [h]
  rfl

end

variable {α : Type} {Γ : Context α} {d : α → ℕ} {t : ∀ z, TopQuestion (d z)}
   {B U : ∀ z, Slice (t z).J} {i : ∀ z, Fin (t z).q}
   [v : ∀ z, (B z).VectorLayer (U z)] {a : ∀ z, GeneratorCoset (Affine.Pair (t z))}
   (solve : Solver)
   (h : Affine.Chart Γ t B U i) (hs : ∀ z, SolvableSection (B z).group (U z).group)
   (e : ∀ z, Site ((t z).quotient (B z)) ((B z).passage (U z) (v z).strict.le) (i z) (a z))
   (hg : PermList Γ (fun z => (a z).generators.map (Wreath.square (t z).faithful)))
   (hr : Scan.Table Γ (fun z => Wreath.square (t z).faithful (a z).rep))

include h hg hr

set_option maxHeartbeats 600000 in
theorem siteInput : Input Γ (fun z => problem (t z) (B z) (U z) (hs z) (e z)) := by
  have m := h.toSlot.points
  refine ⟨⟨h.prime,m.add m,h.count,?_,h.basis,h.actions e hg⟩,h.offsets e hg,h.goal e hr⟩
  apply Word.congr (Affine.numbered_gens (t := t) (p := a) hg)
  intro z
  simp only [numbered]
  rfl

include solve in
set_option maxHeartbeats 600000 in
theorem siteAnswer
    (hl : ∀ z, 2^(a z).generators.length ≤ Nat.card (Affine.Pair (t z))) :
    Word Γ (fun z => reply (Wreath.square (t z).faithful)
       ((t z).leaves (B z) (U z) (hs z) (v z) (i z) (a z) (e z) (hl z)).data.answer) := by
   let X := fun z => problem (t z) (B z) (U z) (hs z) (e z)
   have hw := solve (siteInput h hs e hg hr)
   have hy : Word Γ (fun z => reply (Affine.numbered (t z) (a z)) (X z).solve.answer) := by
      apply hw.congr
      intro z
      simp only [numbered]
      rfl
   exact shift (fun z => Wreath.square (t z).faithful)
      (fun z => (listGroup (a z).generators).subtype)
      (fun z => (a z).rep) (fun z => (X z).solve.answer)
      (h.toSlot.points.add h.toSlot.points) hr hy

end GI.RAM.First.Quartic.Inflation.Solvable
