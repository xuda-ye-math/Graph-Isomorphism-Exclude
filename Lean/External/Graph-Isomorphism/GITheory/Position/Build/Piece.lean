module

public import GITheory.Position.Local
public import GITheory.Group.Blocks

@[expose] public section

/-!
# Setwise stabilizers and transitive regions

Every orbit is a region. A maximal proper invariant partition of a
nonsingleton region will supply its children.
-/

noncomputable section
namespace GI.Position.LocalAction

variable {S X : Type*} [Group S] {D : Slots S X} (R : LocalAction D)

def stab (U : Finset X) : Subgroup S where
  carrier := {g | ∀ x, R.move g x ∈ U ↔ x ∈ U}
  one_mem' x := by simp
  mul_mem' {g h} hg hh x := by rw [map_mul, Equiv.Perm.mul_apply, hg, hh]
  inv_mem' {g} hg x := by
    have h := hg (R.move g⁻¹ x)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply] at h
    exact h.symm

theorem mem_stab {U : Finset X} {g : S} :
    g ∈ R.stab U ↔ ∀ x, R.move g x ∈ U ↔ x ∈ U := Iff.rfl

theorem stab_one {U : Finset X} (hu : U.card = 1) {x : X} (hx : x ∈ U) :
    R.stab U = (R.atSlot x).C := by
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp hu
  have he := Finset.mem_singleton.mp hx
  subst z
  ext g
  rw [R.mem_stab, R.fixes]
  simp only [Finset.mem_singleton]
  exact ⟨fun h => (h x).mpr rfl, fun h y => by
    conv_lhs => rhs; rw [← h]
    exact (R.move g).injective.eq_iff⟩

structure Region (U : Finset X) : Prop where
  nonempty : U.Nonempty
  moves : ∀ x ∈ U, ∀ y ∈ U, ∃ g ∈ R.stab U, R.move g x = y

abbrev Piece := {U : Finset X // R.Region U}

def internal (P : R.Piece) : RightAction (R.stab P.val) P.val :=
  RightAction.ofPerm (R.restrict (R.stab P.val).subtype P.val fun g => g.property)

theorem internal_val (P : R.Piece) (g : R.stab P.val) (x : P.val) :
    ((R.internal P).act x g).val = R.move g.val⁻¹ x.val := by
  rw [internal, RightAction.ofPerm_act, ← map_inv]
  rfl

theorem transitive (P : R.Piece) : (R.internal P).Transitive := by
  intro x y
  obtain ⟨g,hg,he⟩ := P.property.moves x x.property y y.property
  refine ⟨(⟨g,hg⟩ : R.stab P.val)⁻¹,Subtype.ext ?_⟩
  rw [R.internal_val, Subgroup.coe_inv, inv_inv]
  exact he

variable [Fintype X]

open scoped Classical in
def orbit (x : X) : Finset X :=
  Finset.univ.filter fun y => ∃ g : S, R.move g x = y

@[simp] theorem mem_orbit {x y : X} : y ∈ R.orbit x ↔ ∃ g, R.move g x = y := by
  simp [orbit]

theorem orbit_self (x : X) : x ∈ R.orbit x :=
  R.mem_orbit.mpr ⟨1,by simp⟩

theorem orbit_root (x : X) : R.stab (R.orbit x) = ⊤ := by
  apply top_unique
  intro g _ y
  rw [R.mem_orbit, R.mem_orbit]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨g⁻¹*k, by simp [hk]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨g*k,by simp⟩

def root (x : X) : R.Piece :=
  ⟨R.orbit x, ⟨x,R.orbit_self x⟩, by
    intro y hy z hz
    obtain ⟨g,rfl⟩ := R.mem_orbit.mp hy
    obtain ⟨k,rfl⟩ := R.mem_orbit.mp hz
    exact ⟨k*g⁻¹, (R.orbit_root x).symm ▸ Subgroup.mem_top _, by simp⟩⟩

theorem orbit_eq {x y z : X} (hx : z ∈ R.orbit x) (hy : z ∈ R.orbit y) :
    R.orbit x = R.orbit y := by
  obtain ⟨g,rfl⟩ := R.mem_orbit.mp hx
  obtain ⟨k,hk⟩ := R.mem_orbit.mp hy
  ext w
  rw [R.mem_orbit, R.mem_orbit]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u*(g⁻¹*k),by simp [hk]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u*(k⁻¹*g),by simp [← hk]⟩

end GI.Position.LocalAction
