module

public import GITheory.Position.Residual
public import GITheory.Bound.Intersection.Wreath

@[expose] public section

/-!
# Position actions with explicit local coordinates

Use the actual image on a slot of its stabilizer. The ambient group G
may be larger than any of these images. The support tests are exactly
the outer fixed-point and local identity conditions in the right action.
-/

noncomputable section
namespace GI.Position.WreathAction

universe u v

variable {S : Type u} {G X : Type v} [Group S] [Group G] (f : S →* Wreath G X)

def fixed (x : X) : Subgroup S where
  carrier := {g | (f g).outer x = x}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change (f g).outer x = x at hg
    change (f h).outer x = x at hh
    change (f (g*h)).outer x = x
    simp [hh,hg]
  inv_mem' {g} hg := by
    change (f g).outer x = x at hg
    change (f g⁻¹).outer x = x
    simp only [map_inv, Wreath.inv_outer, Equiv.Perm.inv_eq_iff_eq]
    exact hg.symm

def localMap (x : X) : fixed f x →* G where
  toFun g := (f g.val).base x
  map_one' := by simp
  map_mul' g h := by
    have he : (f g.val).outer⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr
      (show (f g.val).outer x = x from g.property).symm
    simp [he]

def idle (x : X) := (localMap f x).ker.map (fixed f x).subtype

theorem idle_iff {x : X} {g : S} : g ∈ idle f x ↔ (f g).outer x = x ∧ (f g).base x = 1 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property, MonoidHom.mem_ker.mp hy⟩
  · rintro ⟨hx,hg⟩
    exact ⟨⟨g,hx⟩,MonoidHom.mem_ker.mpr hg,rfl⟩

def slots : Slots S X where
  idle := idle f
  translate g := (f g).outer
  carry g h x he := by
    obtain ⟨hx,hb⟩ := (idle_iff f).mp he
    have hi : (f h).outer.symm x = x := Equiv.Perm.inv_eq_iff_eq.mpr hx.symm
    rw [idle_iff]
    simp [hx,hi,hb]

variable [Finite S]

def observation (x : X) : Observation.{u,v} S where
  C := fixed f x
  Q := (localMap f x).range
  group := inferInstance
  finite := Finite.of_surjective _ (localMap f x).rangeRestrict_surjective
  act := (localMap f x).rangeRestrict

def action : LocalAction.{u,v,v} (slots f) where
  move := (Wreath.projection G X).comp f
  atSlot := observation f
  fixes _ _ := Iff.rfl
  trivial x := by
    change (localMap f x).rangeRestrict.ker.map _ = (localMap f x).ker.map _
    rw [MonoidHom.ker_rangeRestrict]
    rfl

variable [Fintype X]

omit [Finite S] in
theorem support_iff {K : Subgroup S} {x : X} :
    x ∈ (slots f).support K ↔ ∃ g ∈ K, (f g).outer x ≠ x ∨ (f g).base x ≠ 1 := by
  rw [Slots.mem_support]
  change (¬ ∀ ⦃g⦄, g ∈ K → g ∈ idle f x) ↔ _
  simp only [idle_iff]
  push Not
  exact exists_congr fun _ => and_congr_right fun _ => imp_iff_not_or

theorem residual (hprim : PrimitiveOrder.{u,v} (Fintype.card X)) {t : ℕ}
    (ht : 0 < t) (hx : Fintype.card X ≤ 2^t)
    (hl : ∀ x, Nat.card (localMap f x).range ≤ 2^t)
    (c : CompositionChain (S ⧸ (slots f).kernel t)) :
    c.beta ≤ 2^(245 * Fintype.card X) :=
  (action f).residual hprim ht hx hl c

end GI.Position.WreathAction
