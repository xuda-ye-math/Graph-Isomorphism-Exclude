module

public import Isomorphism.SingleExponential.Chief.Render.Separation
public import GIMachine.First.Direct.Extension.Stabilizer

@[expose] public section

/-!
# Stabilizer generators of a mixed label

Reordering preserves the tests made in the Schreier traversal. Reading
the traversal on the observed labels thus gives the subgroup generators
in the exact order used by the mixed solver.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Tables GI.FiniteAlgebra.Transport

private theorem values {G : Type} [Group G] {k m n : ℕ} (D : Numbered k n G)
    (ρ : RightAction G (Fin m)) (i : Fin m) :
    (Fixed.Scope.stabilizer D ρ i).gens.map (fun g => g.val) =
      Sift.stabilizerList ρ i D.gens :=
  inside_map _ _ (by rw [Sift.stabilizerList_correct, D.generated, top_inf_eq])

theorem Point.generators {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row) :
    (z.atom r).gens.map (fun g => g.val) =
      Sift.stabilizerList (z.C.orderedChart z.main).labels r z.M.gens := by
  have h := ((z.C.jointChart z.main).reordered_tests (z.C.jointOrder z.main) r).stabilizerList_eq
  refine Eq.trans ?_ h.symm
  unfold Frame.Chief.AtomRow.gens GI.Vector.Coordinates.Decomposition.Scheme.labelGens asMembers
  rw [List.map_map]
  exact (List.attach_map_val (f := id)).trans (List.map_id _)

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val))

include w hr in
theorem Shown.generatorsOfLabels (l : Labels Γ z) :
    PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))) := by
  let R := fun i => GI.Vector.Homogeneous.Relative.presentation (z i).M
  let a := fun i => ((z i).C.orderedChart (z i).main).labels
  let m := fun i => ((z i).C.jointRows (z i).main).length
  have hm : Num Γ m := l.count
  have ha : PermList Γ (fun i => (z i).M.gens.map (a i).toPerm) := l.gens
  have pairs := Direct.Extension.paired (fun i => (z i).M.gens)
    (fun i => (z i).u) (fun i => (a i).toPerm) w.data.degree hm w.data.perms ha
  have h := Direct.Extension.ordered R a r (fun i => (z i).u) w.data.degree hm hr pairs
  apply Word.congr h
  intro i
  apply congrArg (Codec.permutation (z i).m).list.put
  have e : ((Fixed.Scope.stabilizer (R i) (a i) (r i)).gens.map (fun g => g.val)) =
      ((z i).atom (r i)).gens.map (fun g => g.val) := by
    rw [(z i).generators]
    exact values (R i) (a i) (r i)
  simpa only [List.map_map,Function.comp_def] using! congrArg (List.map (z i).u) e

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
