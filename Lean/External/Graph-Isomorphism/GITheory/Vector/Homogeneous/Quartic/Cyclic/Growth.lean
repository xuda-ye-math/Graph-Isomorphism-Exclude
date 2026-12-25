module

public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Radical
public import GITheory.Group.Maps.Derived

@[expose] public section

/-!
# Growing a relative core by solvable layers

Maintain a normal subgroup E of class at most two. Put A = Z(E) and
C = C_K(E). If the solvable radical of C exceeds A, its last derived
term outside A gives a strict class-two extension of E. The center is
allowed to grow at the same step. Each such extension at least doubles
the order of E.
-/

namespace GI.Quartic

open Subgroup

variable {G : Type} [Group G] {K : Subgroup G} {E R D : Subgroup K}

def innerCenter {Y : Type} [Group Y] (E : Subgroup Y) : Subgroup Y :=
  E ⊓ centralizer (E : Set Y)

structure CoreStage (K : Subgroup G) (E : Subgroup K) : Prop where
  stable : (E.map K.subtype).Normal
  central : ⁅E,E⁆ ≤ centralizer (E : Set K)

structure InnerRadical (K : Subgroup G) (E R : Subgroup K) : Prop where
  stable : (R.map K.subtype).Normal
  inside : R ≤ centralizer (E : Set K)
  solvable : Group.IsSolvable R
  full : ∀ N : Subgroup K, (N.map K.subtype).Normal → Group.IsSolvable N →
    N ≤ centralizer (E : Set K) → N ≤ R

theorem class_two_solvable {Y : Type} [Group Y] {A N : Subgroup Y}
    [IsMulCommutative A] (hc : ⁅N,N⁆ ≤ A) : Group.IsSolvable N := by
  rw [Group.isSolvable_def]
  refine ⟨2,?_⟩
  apply Subgroup.map_injective N.subtype_injective
  rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ,Subgroup.derivedSeries_zero,
    map_commutator,map_commutator,Subgroup.map_top,subtype_range,Subgroup.map_bot]
  exact bot_unique ((commutator_mono hc hc).trans
    (commutator_eq_bot_iff_le_centralizer.mpr
      (le_centralizer_iff_isMulCommutative.mpr inferInstance)).le)

theorem index_drop {Y : Type} [Group Y] [Finite Y] {U V : Subgroup Y} (h : U < V) :
    2 * V.index ≤ U.index := by
  have hne : U.relIndex V ≠ 1 := mt relIndex_eq_one.mp (not_le_of_gt h)
  have hp : 0 < U.relIndex V := Nat.pos_of_ne_zero (U.subgroupOf V).index_ne_zero_of_finite
  rw [← relIndex_mul_index h.le]
  exact Nat.mul_le_mul_right _ (by omega)

theorem log_index_drop {Y : Type} [Group Y] [Finite Y] {U V : Subgroup Y} (h : U < V) :
    Nat.log 2 V.index < Nat.log 2 U.index := by
  have he := Nat.log_mono_right (b := 2) (index_drop h)
  rwa [Nat.mul_comm,Nat.log_mul_base (by decide) V.index_ne_zero_of_finite] at he

namespace CoreStage

theorem initial (K : Subgroup G) : CoreStage K ⊥ :=
  ⟨by rw [Subgroup.map_bot]; infer_instance,(commutator_le_left _ _).trans bot_le⟩

variable [K.Normal] (s : CoreStage K E)

include s

theorem center_normal : ((innerCenter E).map K.subtype).Normal := by
  have := s.stable
  have := ambient_centralizer (E := E)
  rw [innerCenter,map_inf _ _ _ K.subtype_injective]
  infer_instance

theorem grow (hn : (D.map K.subtype).Normal) (hd : D ≤ centralizer (E : Set K))
    (hc : ⁅D,D⁆ ≤ innerCenter E) (hD : ¬ D ≤ innerCenter E) :
    CoreStage K (E ⊔ D) ∧ E < E ⊔ D := by
  have := s.stable
  have : E.Normal := Normal.of_map_subtype s.stable
  have : (innerCenter E).Normal := Normal.of_map_subtype s.center_normal
  have ha : innerCenter E ≤ centralizer ((E ⊔ D : Subgroup K) : Set K) := by
    apply le_centralizer_iff.mpr
    exact sup_le (le_centralizer_iff.mp inf_le_right) (hd.trans (centralizer_le inf_le_left))
  refine ⟨⟨by rw [Subgroup.map_sup]; infer_instance,?_⟩,?_⟩
  · exact (Linear.Core.sup_commutator (le_inf (commutator_le_left _ _) s.central) hc hd).trans ha
  exact lt_of_le_not_ge le_sup_left (fun he => hD (le_inf (le_sup_right.trans he) hd))

theorem finish (r : InnerRadical K E R) (he : R ≤ innerCenter E) :
    RelativeCore K (innerCenter E) E := by
  have : E.Normal := Normal.of_map_subtype s.stable
  have ha : IsMulCommutative (innerCenter E) :=
    le_centralizer_iff_isMulCommutative.mp (inf_le_right.trans (centralizer_le inf_le_left))
  refine ⟨ha,s.center_normal,s.stable,inf_le_left,inf_le_right,
    le_inf (commutator_le_left _ _) s.central,le_rfl,?_⟩
  exact fun N hn hN hc => (r.full N hn (class_two_solvable hc) hN).trans he

theorem from_chief (c : ChiefSeries (centralizer (E : Set K)) ⊤) :
    InnerRadical K E (c.intersection.map (centralizer (E : Set K)).subtype) := by
  let C := centralizer (E : Set K)
  have := s.stable
  have : (C.map K.subtype).Normal := ambient_centralizer
  have := c.intersection_characteristic
  refine ⟨ambient_characteristic _,map_subtype_le _,
    Group.isSolvable_of_surjective (C.subtype.subgroupMap_surjective _),?_⟩
  intro N hn hs hle
  have : N.Normal := Normal.of_map_subtype hn
  have : Group.IsSolvable (N.subgroupOf C) :=
    Group.isSolvable_of_isSolvable_injective (f := (subgroupOfEquivOfLe hle).toMonoidHom)
      (subgroupOfEquivOfLe hle).injective
  intro x hx
  exact ⟨⟨x,hle hx⟩,c.le_intersection (N.subgroupOf C) hx,rfl⟩

end CoreStage

end GI.Quartic
