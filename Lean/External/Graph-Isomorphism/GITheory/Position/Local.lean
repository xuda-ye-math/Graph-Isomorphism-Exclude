module

public import GITheory.Position.Preimage

@[expose] public section

/-!
# Vanishing on a small invariant set of positions

A simple factor too large for the permutation domain and every local
group has a lift acting trivially on all these positions. This argument
uses no subquotient classification or wreath-product size estimate.
-/

namespace GI.Position

variable {S X G T : Type*} [Group S] [Group G] [Group T] {D : Slots S X}

universe u v z

structure LocalAction {S : Type u} {X : Type v} [Group S] (D : Slots S X) where
  move : S →* Equiv.Perm X
  atSlot : X → Observation.{u,z} S
  fixes : ∀ (x : X) (g : S), g ∈ (atSlot x).C ↔ move g x = x
  trivial : ∀ x, (atSlot x).silent = D.idle x

namespace LocalAction

variable (R : LocalAction D)

def restrict (i : G →* S) (U : Finset X)
    (h : ∀ (g : G) x, R.move (i g) x ∈ U ↔ x ∈ U) : G →* Equiv.Perm U where
  toFun g := (R.move (i g)).subtypePerm (h g)
  map_one' := by
    ext x
    simp
  map_mul' g k := by
    apply Equiv.Perm.ext
    intro x
    apply Subtype.ext
    change R.move (i (g*k)) x.val = R.move (i g) (R.move (i k) x.val)
    rw [map_mul, map_mul, Equiv.Perm.mul_apply]

theorem fixed_of_restrict {i : G →* S} {U : Finset X}
    {h : ∀ (g : G) x, R.move (i g) x ∈ U ↔ x ∈ U}
    {g : G} (he : R.restrict i U h g = 1) {x : X} (hx : x ∈ U) :
    R.move (i g) x = x :=
  congrArg Subtype.val (Equiv.Perm.congr_fun he ⟨x,hx⟩)

variable [Finite G] [IsSimpleGroup T] [Group.IsPerfect T] {p : G →* T}

theorem inactive (L : Lift p) (i : L.J →* S) (U : Finset X)
    (h : ∀ (g : L.J) x, R.move (i g) x ∈ U ↔ x ∈ U)
    (hperm : U.card.factorial < Nat.card T)
    (hlocal : ∀ x ∈ U, Nat.card (R.atSlot x).Q < Nat.card T) :
    ∀ x ∈ U, i.range ≤ D.idle x := by
  have he (g : L.J) : R.restrict i U h g = 1 :=
    L.small (R.restrict i U h) (by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]; exact hperm) g
  intro x hx
  have hc (g : L.J) : i g ∈ (R.atSlot x).C :=
    (R.fixes x _).mpr (R.fixed_of_restrict (he g) hx)
  let q := (R.atSlot x).act.comp (i.codRestrict (R.atSlot x).C hc)
  rintro _ ⟨g,rfl⟩
  rw [← R.trivial, (R.atSlot x).mem_silent (hc g)]
  exact L.small q (hlocal x hx) g

end LocalAction
end GI.Position
