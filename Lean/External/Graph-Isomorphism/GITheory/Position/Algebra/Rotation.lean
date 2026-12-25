module

public import GITheory.Position.Algebra.Central

@[expose] public section

/-!
# Killing a surjective subgroup in the semisimple case

Commutation downstairs puts the mixed commutator in the projection
kernel. This kernel commutes with the centralizing lifts on the ring.
Apply the three subgroups lemma modulo the kernel of the representation,
then use linearity on the empty-extra-position test.
-/

namespace GI.Position.LiftCover

open scoped commutatorElement

universe u v

variable {E R : Type*} {S : Type u} [Group E] [Group S] [Ring R]

theorem rotate {C D N : Subgroup E} [N.Normal] (h : ⁅⁅C,D⁆,C⁆ ≤ N) :
    ⁅⁅C,C⁆,D⁆ ≤ N := by
  let p := QuotientGroup.mk' N
  have he (H : Subgroup E) : H.map p = ⊥ ↔ H ≤ N := by
    rw [eq_bot_iff, Subgroup.map_le_iff_le_comap]
    change H ≤ p.ker ↔ _
    rw [QuotientGroup.ker_mk']
  rw [← he, Subgroup.map_commutator, Subgroup.map_commutator]
  rw [← he, Subgroup.map_commutator, Subgroup.map_commutator] at h
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h
    (by rw [Subgroup.commutator_comm (D.map p)]; exact h)

variable (M : LiftCover E S R)

theorem commutes_iff {x y : E} :
    Commute (M.act x) (M.act y) ↔ ⁅x,y⁆ ∈ M.act.ker := by
  rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul]
  constructor
  · intro h
    rw [h.eq, M.right_cancel, M.cancel]
  · intro h
    have e := congrArg (fun z => z * M.act y * M.act x) h
    simp only [mul_assoc, M.cancel', mul_one, one_mul] at e
    exact e

variable {K L : Subgroup S}

theorem mixed (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l) :
    ⁅⁅M.centerOver K,M.centerOver K⁆,L.comap M.q⁆ ≤ M.act.ker := by
  apply rotate
  have hi : ⁅M.centerOver K,L.comap M.q⁆ ≤ M.q.ker := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (hc _ (M.center_q hx) _ hy).eq
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  exact M.commutes_iff.mp (M.center_commutes hy (M.kernel x (hi hx))).symm

theorem span_commutes (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l)
    {x : E} (hx : x ∈ ⁅M.centerOver K,M.centerOver K⁆)
    {a : R} (ha : a ∈ M.span L) : Commute (M.act x) a := by
  refine M.span_induction (p := Commute (M.act x)) ?_ (Commute.zero_right _)
    (fun _ _ => Commute.add_right) (fun _ => Commute.neg_right) ha
  intro l hl b
  have h1 : Commute (M.act x) (M.act l) := M.commutes_iff.mpr
    (Subgroup.commutator_le.mp (M.mixed hc) x hx l hl)
  exact h1.mul_right (M.center_commutes (Subgroup.commutator_le_self _ hx) b.property)

theorem kills [Group.IsPerfect K]
    (hs : (M.centerOver K).map M.q = K)
    (hc : ∀ k ∈ K, ∀ l ∈ L, Commute k l)
    (hp : ∀ g : E, M.q g ∈ K → M.act g ∈ M.span L) :
    ∃ H : Subgroup E, H.map M.q = K ∧ H ≤ M.act.ker := by
  let D := ⁅M.centerOver K,M.centerOver K⁆
  refine ⟨⁅D,D⁆,derived_image (derived_image hs),Subgroup.commutator_le.mpr ?_⟩
  intro x hx y hy
  apply M.commutes_iff.mp
  exact M.span_commutes hc hx (hp y (M.center_q (Subgroup.commutator_le_self _ hy)))

open WreathAction

theorem semisimple [Finite S] [Finite R] [IsSemisimpleRing M.B]
    {A X : Type v} [Group A] [Fintype X] [DecidableEq X]
    (base : DoubleTest.{u,v}) (f : S →* Wreath A X)
    (hf : Function.Injective f) (K : Subgroup S) [Group.IsPerfect K]
    (I : Finset X) (hk : (slots f).support K ⊆ I) (h : M.Passes f I K) :
    ∃ H : Subgroup E, H.map M.q = K ∧ H ≤ M.act.ker :=
  M.kills (M.center_onto (M.fixes f I K base hf hk h))
    (fun _ ha _ hb => commute f hf hk ha hb) (M.base_test f I K h)

end GI.Position.LiftCover
