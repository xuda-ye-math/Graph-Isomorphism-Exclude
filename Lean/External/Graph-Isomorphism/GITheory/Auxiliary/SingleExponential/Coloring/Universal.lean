module

public import GITheory.Auxiliary.SingleExponential.Coloring.Separation

@[expose] public section

/-!
# A universal permutation domain with singly exponential cardinality

The coset model stores one copy of the oriented orbit for each ordinary
assignment of bounded cost. It allows repeated copies, avoiding a separate
canonicalization of color histograms. Different subgroups have different
orbit partitions. More precisely, preserving every orbit of a subgroup
already implies membership in that subgroup.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv

abbrev Tests (X : Type*) [Fintype X] := Cheap X (2000*Fintype.card X)

abbrev Domain (X : Type*) [Fintype X] [DecidableEq X] :=
  Σ c : Tests X, Perm X ⧸ oriented c.val

variable {X : Type*} [Fintype X] [DecidableEq X]

def origin (c : Tests X) : Domain X := ⟨c,QuotientGroup.mk 1⟩

instance domain_nonempty : Nonempty (Domain X) :=
  ⟨origin ⟨fun _ => [],by simp [cost]⟩⟩

theorem domain_card (X : Type*) [Fintype X] [DecidableEq X] :
    Nat.card (Domain X) ≤ 2^(8003*Fintype.card X) := by
  classical
  let _ := Fintype.ofFinite (Tests X)
  rw [Nat.card_sigma]
  have hs (c : Tests X) : Nat.card (Perm X ⧸ oriented c.val) ≤ 2^(4002*Fintype.card X) := by
    rw [← Subgroup.index_eq_card]
    exact (oriented_index c.property).trans_eq (congrArg (2^·) (by omega))
  refine (Finset.sum_le_sum (fun c _ => hs c)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
  refine (Nat.mul_le_mul_right _ (cheap_card (X := X) (2000*Fintype.card X))).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def move (X : Type*) [Fintype X] [DecidableEq X] : Perm X →* Perm (Domain X) where
  toFun g :=
    { toFun := fun x => ⟨x.1,g • x.2⟩
      invFun := fun x => ⟨x.1,g⁻¹ • x.2⟩
      left_inv := by rintro ⟨c,q⟩; simp
      right_inv := by rintro ⟨c,q⟩; simp }
  map_one' := by apply Perm.ext; rintro ⟨c,q⟩; simp
  map_mul' g h := by apply Perm.ext; rintro ⟨c,q⟩; simp [mul_smul]

theorem at_origin (c : Tests X) (g k : Perm X) :
    move X g (origin c) = move X k (origin c) ↔ k⁻¹*g ∈ oriented c.val := by
  have he (u : Perm X) : move X u (origin c) = ⟨c,QuotientGroup.mk u⟩ := by
    change (⟨c,QuotientGroup.mk (u*1)⟩ : Domain X) = _
    rw [mul_one]
  rw [he,he]
  exact ⟨fun e => QuotientGroup.eq.mp (eq_of_heq (Sigma.mk.inj e.symm).2),
    fun h => congrArg (Sigma.mk c) (QuotientGroup.eq.mpr h).symm⟩

def orbitPreserving (K : Subgroup (Perm X)) : Subgroup (Perm X) where
  carrier := {g | ∀ x, ∃ k ∈ K, move X g x = move X k x}
  one_mem' _ := ⟨1,K.one_mem,rfl⟩
  mul_mem' {g h} hg hh x := by
    obtain ⟨k,hk,he⟩ := hh x
    obtain ⟨l,hl,hf⟩ := hg (move X k x)
    exact ⟨l*k,K.mul_mem hl hk,by rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,he,hf]⟩
  inv_mem' {g} hg x := by
    obtain ⟨k,hk,he⟩ := hg ((move X g).symm x)
    rw [apply_symm_apply] at he
    refine ⟨k⁻¹,K.inv_mem hk,?_⟩
    rw [map_inv,map_inv,Perm.inv_def,Perm.inv_def]
    exact ((move X k).symm_apply_eq.mpr he).symm

theorem orbitPreserving_eq (K : Subgroup (Perm X)) : orbitPreserving K = K := by
  have hle : K ≤ orbitPreserving K := fun k hk _ => ⟨k,hk,rfl⟩
  refine le_antisymm (detects X _ _ hle ?_) hle
  intro c hc g hg
  obtain ⟨k,hk,he⟩ := hg (origin ⟨c,hc⟩)
  exact ⟨k,hk,(at_origin _ _ _).mp he⟩

theorem universal {K H : Subgroup (Perm X)}
    (h : ∀ x y, (∃ k ∈ K, move X k x = y) ↔ ∃ k ∈ H, move X k x = y) : K = H := by
  apply le_antisymm
  · rw [← orbitPreserving_eq H]
    exact fun g hg x => by
      obtain ⟨k,hk,he⟩ := (h x _).mp ⟨g,hg,rfl⟩
      exact ⟨k,hk,he.symm⟩
  rw [← orbitPreserving_eq K]
  exact fun g hg x => by
    obtain ⟨k,hk,he⟩ := (h x _).mpr ⟨g,hg,rfl⟩
    exact ⟨k,hk,he.symm⟩

end GI.Auxiliary.SingleExponential.Coloring
