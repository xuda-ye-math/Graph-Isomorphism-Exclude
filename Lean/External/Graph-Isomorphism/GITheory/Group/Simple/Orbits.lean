module

public import GITheory.Group.Simple.Regular

@[expose] public section

/-!
# Orbit partitions in the reduction to primitive actions

A nontrivial normal subgroup of a faithful primitive action is
transitive. More generally, if the action has a nontrivial quotient
and no nontrivial proper invariant partition, it is already primitive.
This allows transitive and intransitive inputs to use the same
induction step.
-/

namespace GI.RightAction

variable {G X T : Type*} [Group G] [Group T] (ρ : RightAction G X)

def orbitPartition (M : Subgroup G) : Setoid X where
  r x y := ∃ g ∈ M, ρ.act x g = y
  iseqv := {
    refl := fun x => ⟨1, M.one_mem, ρ.act_one x⟩
    symm := by
      rintro x y ⟨g, hg, rfl⟩
      exact ⟨g⁻¹, M.inv_mem hg, ρ.act_inv x g⟩
    trans := by
      rintro x y z ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
      exact ⟨g * h, M.mul_mem hg hh, ρ.act_mul x g h⟩ }

theorem orbit_invariant (M : Subgroup G) [hm : M.Normal] : ρ.Invariant (ρ.orbitPartition M) := by
  rintro x y ⟨g, hg, rfl⟩ a
  refine ⟨a⁻¹ * g * a⁻¹⁻¹, hm.conj_mem g hg a⁻¹, ?_⟩
  rw [inv_inv, ρ.act_mul, ρ.act_mul, ρ.act_inv]

theorem orbit_bot (M : Subgroup G) (hb : ρ.orbitPartition M = ⊥) : M ≤ ρ.toPerm.ker := by
  intro g hg
  apply (ρ.ker_iff_fixed g).mpr
  intro x
  have h : ρ.orbitPartition M x (ρ.act x g) := ⟨g, hg, rfl⟩
  rw [hb, Setoid.bot_def] at h
  exact h.symm

theorem orbit_top (M : Subgroup G) (ht : ρ.orbitPartition M = ⊤) :
    (ρ.comap M.subtype).Transitive := by
  intro x y
  obtain ⟨g, hg, he⟩ := Setoid.eq_top_iff.mp ht x y
  exact ⟨⟨g, hg⟩, he⟩

variable {ρ}

theorem Primitive.normal_transitive (h : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    (M : Subgroup G) [M.Normal] (hne : M ≠ ⊥) : (ρ.comap M.subtype).Transitive := by
  rcases h.partitions _ (ρ.orbit_invariant M) with hb | ht
  · exact False.elim (hne (bot_unique ((ρ.orbit_bot M hb).trans (ρ.toPerm.ker_eq_bot hf).le)))
  · exact ρ.orbit_top M ht

theorem Primitive.range (h : ρ.Primitive) :
    (ofPerm ρ.toPerm.range.subtype).Primitive := by
  let σ := ofPerm ρ.toPerm.range.subtype
  have he (x : X) (g : G) : σ.act x (ρ.toPerm.rangeRestrict g) = ρ.act x g :=
    ρ.inv_toPerm_apply g x
  refine ⟨?_, h.nontrivial, ?_⟩
  · intro x y
    obtain ⟨g, rfl⟩ := h.transitive x y
    exact ⟨_, he x g⟩
  · intro r hr
    apply h.partitions
    intro x y hxy g
    rw [← he, ← he]
    exact hr hxy _

theorem primitive_or_partition [Nontrivial T] (p : G →* T) (hp : Function.Surjective p)
    (hk : ρ.toPerm.ker ≤ p.ker) :
    ρ.Primitive ∨ ∃ r : Setoid X, ρ.Invariant r ∧ r ≠ ⊥ ∧ r ≠ ⊤ := by
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  obtain ⟨g, rfl⟩ := hp t
  have hg : g ∉ ρ.toPerm.ker := fun h => ht (hk h)
  have hne : Nontrivial X := by
    by_contra! hs
    exact hg ((ρ.ker_iff_fixed g).mpr (fun x => Subsingleton.elim _ _))
  by_cases h : ∀ r, ρ.Invariant r → r = ⊥ ∨ r = ⊤
  · refine Or.inl ⟨?_, hne, h⟩
    rcases h _ (ρ.orbit_invariant ⊤) with hbot | htop
    · exact False.elim (hg (ρ.orbit_bot _ hbot (Subgroup.mem_top g)))
    · intro x y
      obtain ⟨a, _, he⟩ := Setoid.eq_top_iff.mp htop x y
      exact ⟨a, he⟩
  · push Not at h
    exact Or.inr h

theorem blocks_smaller [Finite X] {r : Setoid X} (hne : r ≠ ⊥) :
    Nat.card (Quotient r) < Nat.card X := by
  apply lt_of_le_of_ne (Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := r)))
  intro he
  have hi := ((Nat.bijective_iff_surjective_and_card (Quotient.mk r)).mpr
    ⟨Quotient.mk_surjective, he.symm⟩).1
  exact hne (bot_unique fun _ _ h => hi (Quotient.sound h))

end GI.RightAction
