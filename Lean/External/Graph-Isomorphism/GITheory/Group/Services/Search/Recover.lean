module

public import GITheory.Group.Services.Search.Dense

@[expose] public section

/-!
# Recovering the minimal normal subgroup from one stabilizer coset

Let D be a nonabelian minimal normal subgroup of the stabilizer S.
Write J for its normal closure in the primitive group and N for the
unique minimal normal subgroup of the latter. If J is larger than N,
then J ∩ S is a direct product of D and N ∩ S. A centralizer search
in any one nonidentity coset of D recovers an element of N ∩ S.
If the search fails then J itself is minimal normal.
-/

namespace GI.Service

open Subgroup

variable {G : Type*} [Group G] {D : Subgroup G} [D.Normal]

theorem minimal_central {R : Subgroup G} [R.Normal] (hm : MinimalNormal D) (hn : ¬ D ≤ R) :
    R ≤ centralizer (D : Set G) := by
  apply le_centralizer_iff.mpr
  apply commutator_eq_bot_iff_le_centralizer.mp
  exact bot_unique ((commutator_le_inf _ _).trans
    ((hm.inf_eq_bot_or_le (N := R)).resolve_right hn).le)

theorem trivial_center (hm : MinimalNormal D) (ha : ¬ IsMulCommutative D)
    {g : G} (hg : g ∈ D) (hc : g ∈ centralizer (D : Set G)) : g = 1 := by
  have he : D ⊓ centralizer (D : Set G) = ⊥ :=
    hm.inf_eq_bot_or_le.resolve_right (mt le_centralizer_iff_isMulCommutative.mp ha)
  exact mem_bot.mp (he ▸ (show g ∈ D ⊓ centralizer (D : Set G) from ⟨hg,hc⟩))

namespace Dense

variable {X : Type*} [Finite X] {ρ : RightAction G X} (hp : ρ.Primitive)
    (hf : Function.Injective ρ.toPerm) (hd : Dense ρ) {N : Subgroup G} [N.Normal]
    (hn : MinimalNormal N) {x : X} {A : Subgroup (ρ.stabilizer x)} [A.Normal]
    (hm : MinimalNormal A)

include hd hp hf hn hm

theorem proper (hne : hull A ≠ N) : ¬ (hull A).subgroupOf (ρ.stabilizer x) ≤ A := by
  intro hl
  have hr : N.subgroupOf (ρ.stabilizer x) ≤ A := fun _ hz => hl
    (hd.least hp hf hn (hull_nontrivial hm.nontrivial) hz)
  have he := (hm.minimal _ inferInstance hr).resolve_left (hd.stabilizer_ne x hn.nontrivial)
  exact hne (hd.hull_eq hp hf hn hm.nontrivial he.ge)

theorem solve (hne : hull A ≠ N) (g : ρ.stabilizer x)
    (hg : g ∈ (hull A).subgroupOf (ρ.stabilizer x)) :
    ∃ y ∈ centralizer (A : Set (ρ.stabilizer x)), y * g⁻¹ ∈ A := by
  have hc := minimal_central hm (mt (hd.hull_eq hp hf hn hm.nontrivial) hne)
  rw [split_hull (onto hp hf x hn.nontrivial) A
    (hd.least hp hf hn (hull_nontrivial hm.nontrivial))] at hg
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp hg
  exact ⟨b,hc hb,by rw [mul_inv_rev,mul_inv_cancel_left]; exact A.inv_mem ha⟩

theorem recover (ha : ¬ IsMulCommutative A) {g : ρ.stabilizer x}
    (hg : g ∈ (hull A).subgroupOf (ρ.stabilizer x))
    (hc : g ∈ centralizer (A : Set (ρ.stabilizer x))) : g.val ∈ N := by
  by_cases he : A ≤ N.subgroupOf (ρ.stabilizer x)
  · rw [hd.hull_eq hp hf hn hm.nontrivial he] at hg
    exact hg
  rw [split_hull (onto hp hf x hn.nontrivial) A
    (hd.least hp hf hn (hull_nontrivial hm.nontrivial))] at hg
  obtain ⟨a,ha',b,hb,rfl⟩ := mem_sup_of_normal_left.mp hg
  have h₁ := minimal_central hm he hb
  have h₂ := (centralizer (A : Set (ρ.stabilizer x))).mul_mem hc
    ((centralizer _).inv_mem h₁)
  rw [mul_inv_cancel_right] at h₂
  rw [trivial_center hm ha ha' h₂,one_mul]
  exact hb

end Dense
end GI.Service
