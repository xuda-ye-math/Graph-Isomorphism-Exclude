module

public import GIReduce.Bound.Height.AlignedTables.Stabilizers

@[expose] public section

/-!
# Transport of the stabilizer labels

The row cuts are characteristic and the Boolean flags are stable
under the top. Thus every element of the independent hull carries
each removed permutation subgroup onto the corresponding one on
the image row, and the computed labels form a permutation action.
-/

namespace GI.Faithful.Linked.Presented

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

theorem move_realize (g : x.P.hull) (i : Fin k) (w : x.Source i) :
    x.realize _ (Copies.move x.P g i w) =
      x.P.value g * x.realize i w * (x.P.value g)⁻¹ := by
  obtain ⟨y,hy,_⟩ := Copies.single x.P i w
  rw [← hy,← Copies.move_rows,x.realize_rows,x.realize_rows,x.P.patch_conj]
  rw [MulAut.conjNormal_apply,map_mul,map_mul,map_inv]

namespace Cuts

variable [Finite G] {x} (T : x.Cuts)

theorem move_removed (g : x.P.hull) (i : Fin k) :
    (T.removed i).map (Copies.move x.P g i).toMonoidHom =
      T.removed (x.P.rows (x.P.read g) i) := by
  rw [removed,removed,← T.flags,← T.stable]
  split
  · exact residual.map _ (Copies.move x.P g i).surjective _
  exact Subgroup.map_bot _

omit [Finite G] in
theorem move_fixed (g : x.P.hull) (i : Fin k) (w : x.Source i) (p : Fin n) :
    x.realize _ (Copies.move x.P g i w) (x.P.value g p) = x.P.value g p ↔
      x.realize i w p = p := by
  rw [x.move_realize,Equiv.Perm.mul_apply,show (x.P.value g)⁻¹ (x.P.value g p) = p from (x.P.value g).symm_apply_apply p,
    Equiv.Perm.mul_apply,(x.P.value g).injective.eq_iff]

variable [DecidableEq G]

theorem invariant : T.names.Invariant x.P.value := by
  intro g p q h
  obtain ⟨hq,he⟩ := (T.same_iff p q).mp h
  apply (T.same_iff _ _).mpr
  rw [x.P.value_moves,x.P.value_moves,hq]
  refine ⟨rfl,?_⟩
  rw [← T.move_removed]
  rintro _ ⟨w,hw,rfl⟩
  exact (move_fixed g _ w p).trans ((he w hw).trans (move_fixed g _ w q).symm)

noncomputable def action := T.invariant.action

theorem action_name (g : x.P.hull) (p : Fin n) :
    T.action g (T.names.name p) = T.names.name (x.P.value g p) :=
  T.invariant.action_name g p

theorem action_owner (g : x.P.hull) (p : Fin n) :
    x.P.owner (T.action g (T.names.name p)) = x.P.rows (x.P.read g) (x.P.owner p) := by
  rw [T.action_name,T.names_owner,x.P.value_moves]

end Cuts
end GI.Faithful.Linked.Presented
