module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Turns

@[expose] public section

/-!
# Choosing the local or ordinary route for S1

Test generators of the actual top on its faithful numbered
domain. A trivial action sends every stage through the two-row
local construction. Otherwise the original frame has nontrivial
top, so the small-index side condition is vacuous.
-/

namespace GI.Faithful.Linked.Paired

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (x : Paired d m s k n G Q)

open GI.Bound GI.Faithful.Ordinary

def topTest := x.numbered.gens.all (fun g => decide (x.numbered.action g = 1))

theorem topTest_iff : x.topTest = true ↔ Subsingleton Q := by
  rw [topTest,List.all_eq_true]
  simp only [decide_eq_true_eq]
  refine ⟨fun h => ?_,fun h g _ => (congrArg x.numbered.action (h.elim g 1)).trans (map_one _)⟩
  have he : listGroup x.numbered.gens ≤ x.numbered.action.ker :=
    (Subgroup.closure_le _).mpr fun g hg => MonoidHom.mem_ker.mpr (h g hg)
  rw [x.numbered.generated] at he
  exact ⟨fun y w => x.numbered.injective
    ((MonoidHom.mem_ker.mp (he (Subgroup.mem_top y))).trans
      (MonoidHom.mem_ker.mp (he (Subgroup.mem_top w))).symm)⟩

theorem trivial (hz : x.topTest = true) (g : G) : x.B.top g = 1 :=
  (x.topTest_iff.mp hz).elim _ _

theorem nontrivial (hz : x.topTest ≠ true) : Nat.clog 2 (Nat.card Q) ≠ 0 := by
  let := Finite.of_injective _ x.numbered.injective
  intro he
  apply hz
  apply x.topTest_iff.mpr
  apply (Nat.card_eq_one_iff_unique.mp _).1
  apply le_antisymm _ (Nat.card_pos (α := Q))
  have h := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card Q)
  rwa [he,pow_zero] at h

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

structure Options (F : Frame j) (c : Rules) (r : Tables.Rates) (p : Monomial) (a : ℕ) : Prop where
  support : Matching.Support c r p j
  more : Matching.Support c r (Input.cube p) j
  further : Matching.Support c r (Input.cube (Input.cube p)) j
  localMore : Input.Focus.Support F c r (Input.cube p) a
  localFurther : Input.Focus.Support F c r (Input.cube (Input.cube p)) a
  width : x.width ≤ p.eval (Scales.mk d).P j.measure
  classBound : GammaHat d G
  rows : ∀ i, Nat.card (x.B.fiber i) ≤ a
  top : Nat.clog 2 (Nat.card Q) ≤ F.topLog
  room : Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 (n*n) + a * Nat.clog 2 (n*n) ≤
    F.scale * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)

variable (H : x.Options F c r p a)

include H in
theorem boundedSide (e : Fin 2) : GammaHat d (x.B.side e).toPerm.range :=
  GammaHat.of_surjective _ (MonoidHom.rangeRestrict_surjective _) H.classBound

include H in
theorem ordinaryLimits (hz : x.topTest ≠ true) : x.Limits F c r p a :=
  ⟨H.support,H.more,H.further,H.width,x.boundedSide H,H.rows,H.room,fun he =>
    False.elim (x.nontrivial hz (Nat.eq_zero_of_le_zero (H.top.trans he.le)))⟩

include H in
theorem localAccess (u v : Perm n) :
    Input.CompactRows.Access (x.diagonal u v) (2*k) F c r p a := by
  have ht := (Nat.le_add_right (Nat.clog 2 (Nat.card Q)) (a * Nat.clog 2 (n*n))).trans
    ((Nat.le_add_right _ _).trans H.room)
  exact ⟨⟨H.support,H.width,ht,fun he => (H.top.trans he.le).trans (Nat.zero_le _)⟩,
    x.parts_width,x.B.square_class (x.boundedSide H),H.localMore,H.localFurther⟩

end GI.Faithful.Linked.Paired
