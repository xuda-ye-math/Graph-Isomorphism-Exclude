module

public import GIReduce.Bound.Height.AlignedTables.Kernel
public import GIReduce.Bound.Ordinary.Diagonal.Simple

@[expose] public section

/-!
# One action for a comparison over a common top

The two actions retain the original fixed number of point names.
They use the same subset of active names. Inactive points are fixed.
The independence condition allows one action to correlate rows of
equal kernel, independently of the correlations on the other side.
-/

namespace GI.Faithful.Linked

open GI.Service Function

structure Window (Q : Type) [Group Q] (k n : ℕ) where
  rows : Q →* Perm k
  owner : Fin n → Fin k
  active : Fin n → Bool

variable {G H Q : Type} [Group G] [Group H] [Group Q] {d m l s k n : ℕ}

structure Panel (D : Window Q k n) (G : Type) [Group G] where
  top : G →* Q
  onto : Surjective top
  action : G →* Perm n
  moves : ∀ g p, D.active p → D.active (action g p) ∧
    D.owner (action g p) = D.rows (top g) (D.owner p)
  unused : ∀ g p, ¬ D.active p → action g p = p

namespace Panel

variable {D : Window Q k n} (P : Panel D G) (R : Panel D H)

def Silent (i : Fin k) (g : G) : Prop := ∀ p, D.owner p = i → P.action g p = p

theorem silent_one (i : Fin k) : P.Silent i 1 :=
  fun _ _ => by rw [map_one,Equiv.Perm.one_apply]

theorem silent_iff (i : Fin k) (g : G) :
    P.Silent i g ↔ ∀ p, D.owner p = i → D.active p → (P.action g)⁻¹ p = p := by
  constructor
  · intro h p hp _
    exact (P.action g).symm_apply_eq.mpr (h p hp).symm
  intro h p hp
  by_cases ha : D.active p
  · exact ((P.action g).symm_apply_eq.mp (h p hp ha)).symm
  exact P.unused _ _ ha

def Same (i j : Fin k) : Prop :=
  ∀ g, P.top g = 1 → (P.Silent i g ↔ P.Silent j g)

def Complete : Prop :=
  ∀ (i : Fin k) (g : G), P.top g = 1 → ∃ y : G, P.top y = 1 ∧ P.Silent i (g*y⁻¹) ∧
    ∀ j, ¬ P.Same j i → P.Silent j y

abbrev Pairs := equalPairs P.top R.top

def left : P.Pairs R →* G := (MonoidHom.fst _ _).comp (P.Pairs R).subtype
def right : P.Pairs R →* H := (MonoidHom.snd _ _).comp (P.Pairs R).subtype
def common : P.Pairs R →* Q := P.top.comp (P.left R)

theorem common_eq (g : P.Pairs R) : P.common R g = R.top (P.right R g) := g.property

theorem common_onto : Surjective (P.common R) := by
  intro q
  obtain ⟨g,hg⟩ := P.onto q
  obtain ⟨h,hh⟩ := R.onto q
  exact ⟨⟨(g,h),hg.trans hh.symm⟩,hg⟩

theorem backward (g : G) (p : Fin n) (hp : D.active p) :
    D.active ((P.action g)⁻¹ p) ∧ D.owner ((P.action g)⁻¹ p) = (D.rows (P.top g))⁻¹ (D.owner p) := by
  have h := P.moves g⁻¹ p hp
  rwa [map_inv,map_inv,map_inv] at h

def twin : Twin (P.Pairs R) Q k n where
  top := P.common R
  rows := RightAction.ofPerm D.rows
  side r := if r = 0 then RightAction.ofPerm (P.action.comp (P.left R))
    else RightAction.ofPerm (R.action.comp (P.right R))
  fiber i := {p | D.owner p = i ∧ D.active p}
  moves := by
    rintro r g _ p ⟨rfl,hp⟩
    split
    · exact (P.backward _ p hp).symm
    rw [P.common_eq]
    exact (R.backward _ p hp).symm

def Joined (u v : Perm n) : Set (P.Pairs R) :=
  {g | P.action (P.left R g) * u = R.action (P.right R g) * v}

theorem equalizer (u v : Perm n) (hu : ∀ p, ¬ D.active p → u p = p)
    (hv : ∀ p, ¬ D.active p → v p = p) :
    (P.twin R).equalizer u⁻¹ v⁻¹ = P.Joined R u v := by
  ext g
  change (∀ i p, D.owner p = i ∧ D.active p →
      u⁻¹ ((P.action (P.left R g))⁻¹ p) = v⁻¹ ((R.action (P.right R g))⁻¹ p)) ↔
    P.action (P.left R g) * u = R.action (P.right R g) * v
  conv_rhs => rw [← inv_inj,mul_inv_rev,mul_inv_rev,Equiv.Perm.ext_iff]
  constructor
  · intro h p
    by_cases hp : D.active p
    · exact h _ p ⟨rfl,hp⟩
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,← map_inv P.action,← map_inv R.action,
      P.unused _ _ hp,R.unused _ _ hp]
    exact (u.symm_apply_eq.mpr (hu p hp).symm).trans (v.symm_apply_eq.mpr (hv p hp).symm).symm
  exact fun h _ p _ => h p

end Panel
end GI.Faithful.Linked
