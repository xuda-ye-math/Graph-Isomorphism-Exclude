module

public import GITheory.Group.Height.Proper.Automorphisms
public import GITheory.Group.Height.Proper.Loss
public import GITheory.Group.Semisimple.Power

@[expose] public section

/-!
# Row mass via the action on positions

The position image costs at most 256 units per position. An element
fixing each position is detected by its individual automorphisms.
The resulting estimate keeps the dependence on the outer mass explicit.
-/

namespace GI.Height.Proper

open Simple Function Subgroup

variable {P I T : Type} [Group P] [Finite P] [Group T] [Finite T]
    [Finite I] [IsSimpleGroup T] [Group.IsPerfect T] {F : Subgroup P} [F.Normal]

theorem automorphisms (B : Subgroup (MulAut (I → T))) :
    mass B ≤ Nat.card I * mass (MulAut T) + 256 * (Nat.card I - 1) := by
  rw [mass.kernel (onIndices B)]
  apply Nat.add_le_add _ (mass.permutation _)
  have hi : Injective (MonoidHom.pi (localAut B)) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    exact mem_bot.mpr (local_separate B x (fun i => congrFun (MonoidHom.mem_ker.mp hx) i))
  exact (mass.injective _ hi).trans (mass.power (MulAut T) I).le

namespace Row

variable {p : I → F →* T} (r : Row p)

include r

theorem mass_lower : Nat.card I * mass T ≤ mass P :=
  r.mass_power.ge.trans (mass.mono F)

theorem positions : Nat.card I ≤ Nat.log 2 (Nat.card P) :=
  (Nat.le_mul_of_pos_right _ (mass.pos T)).trans (r.mass_lower.trans (mass.le_log P))

theorem mass_upper (hc : centralizer (F : Set P) = ⊥) :
    mass P ≤ Nat.card I * mass (MulAut T) + 256 * (Nat.card I - 1) := by
  have hi : Injective (conjugation r.equiv) :=
    (MonoidHom.ker_eq_bot_iff _).mp ((conjugation_kernel r.equiv).trans hc)
  exact (mass.subgroup _ hi).le.trans (automorphisms _)

theorem mass_outer (hc : centralizer (F : Set P) = ⊥) :
    mass P ≤ 129 * mass F + Nat.card I * mass (Outer T) := by
  have hb := r.mass_upper hc
  rw [aut_mass,mul_add] at hb
  have ht : Nat.card I * 2 ≤ Nat.card I * mass T :=
    Nat.mul_le_mul_left _ (two_le_mass T)
  rw [r.mass_power]
  omega

theorem mass_le (hc : centralizer (F : Set P) = ⊥) (ho : mass (Outer T) ≤ mass T) :
    mass P ≤ 130 * mass F := by
  have hs := r.mass_outer hc
  have hh := Nat.mul_le_mul_left (Nat.card I) ho
  rw [← r.mass_power] at hh
  omega

theorem size (hc : centralizer (F : Set P) = ⊥)
    (ho : ¬ NaturalAlternating T → Nat.card (MulAut T) ≤ Nat.card T ^ 2) :
    mass P ≤ 130 * mass F :=
  r.mass_le hc (outer_mass ho)

theorem alt_size (hc : centralizer (F : Set P) = ⊥) (ha : NaturalAlternating T) :
    mass P ≤ Nat.card I * (mass T + 257) := by
  have h := r.mass_upper hc
  rw [aut_mass,alt_outer ha,mul_add] at h
  rw [mul_add]
  omega

end Row
end GI.Height.Proper
