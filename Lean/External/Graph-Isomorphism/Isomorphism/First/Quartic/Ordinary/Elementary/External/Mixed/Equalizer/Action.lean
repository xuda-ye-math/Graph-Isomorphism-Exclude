module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Order

@[expose] public section

/-!
# Relabeling both parts of the wreath action

The local element of a slot is read at its original position.
Together with the transported outer permutation this preserves
the full idle subgroup, so singleton tests retain their anchors.
-/

noncomputable section

namespace GI.Position.Equalizer.Ordered

open GI.Position.Batches GI.Faithful GI.FiniteAlgebra.Transport

variable {G S X P : Type} [Group G] [Group S] [Fintype X] [DecidableEq X]
    (w : S →* Wreath G X) (d : Tables.Subset.Domain X)

def outer : S →* Perm (Fintype.card X) :=
  (number d).permCongrHom.toMonoidHom.comp ((Wreath.projection G X).comp w)

theorem outer_apply (g : S) (i : Fin (Fintype.card X)) :
    (slot d) (outer w d g i) = (w g).outer (slot d i) :=
  (number d).symm_apply_apply _

theorem inverse_apply (g : S) (i : Fin (Fintype.card X)) :
    (slot d) ((outer w d g)⁻¹ i) = (w g).outer⁻¹ (slot d i) := by
  rw [← map_inv,outer_apply,map_inv,Wreath.inv_outer]

def relabel : S →* Wreath G (Fin (Fintype.card X)) where
  toFun g := ⟨fun i => (w g).base (slot d i),outer w d g⟩
  map_one' := by
    refine Wreath.ext (funext fun i => ?_) (map_one _)
    change (w 1).base _ = (1 : G)
    rw [map_one,Wreath.one_base]
  map_mul' g h := by
    refine Wreath.ext (funext fun i => ?_) (map_mul _ _ _)
    change (w (g*h)).base _ = (w g).base _ * (w h).base (slot d ((outer w d g)⁻¹ i))
    rw [map_mul,Wreath.mul_base,inverse_apply]

theorem act (I : Finset (Fin (Fintype.card X))) (z : S × S) :
    (positions w).act (I.map (slot d)) z =
      ((positions (relabel w d)).act I z).map (slot d) := by
  change (I.map (slot d)).map ((w z.1).outer⁻¹).toEmbedding =
    (I.map ((outer w d z.1)⁻¹).toEmbedding).map (slot d)
  rw [Finset.map_map,Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun i => (inverse_apply w d _ i).symm

theorem restriction : MarkedRestriction w d (relabel w d) (slot d) ⊤ :=
  ⟨first d,fun I z _ => act w d I z⟩

variable {w} (R : Domain w P)

def domain : Domain (relabel w d) P where
  action := R.action
  injective := R.injective
  anchor i := R.anchor (slot d i)
  exact i := by
    ext g
    change g ∈ WreathAction.idle (relabel w d) i ↔
      g ∈ R.action.stabilizer (R.anchor (slot d i))
    rw [← R.exact]
    change _ ↔ g ∈ WreathAction.idle w (slot d i)
    rw [WreathAction.idle_iff,WreathAction.idle_iff,← outer_apply,(slot d).injective.eq_iff]
    rfl
  points := R.points
  complete := R.complete

end GI.Position.Equalizer.Ordered

