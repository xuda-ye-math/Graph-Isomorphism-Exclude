module

public import GITheory.Vector.Source.Permutation.Bound

@[expose] public section

/-!
# Multiplicities on a subsequence of normal layers

A finite set of indices may skip arbitrary layers in an increasing
normal chain. When a quotient removes a known multiset of factors,
cancel those entries before bounding the remaining weights. Equal
minimum indices in different layers are counted separately.
-/

namespace GI.Vector.Source.Permutation

universe u

variable {G : Type u} [Group G] [Finite G]

theorem indices.between {K L : Subgroup G} [K.Normal] (h : K ≤ L) :
    indices L = indices K + indices (L ⧸ K.subgroupOf L) := by
  rw [indices.quotient (K.subgroupOf L),indices.congr (Subgroup.subgroupOfEquivOfLe h)]

theorem indices.normal_mono {K L : Subgroup G} [K.Normal] (h : K ≤ L) :
    indices K ≤ indices L := by
  rw [indices.between h]
  exact Multiset.le_add_right _ _

theorem submultiset_chain (N : ℕ → Subgroup G) [∀ i, (N i).Normal] (hm : Monotone N)
    (S : Finset ℕ) (D : ℕ → Multiset ℕ)
    (h : ∀ i ∈ S, D i ≤ indices (N (i+1) ⧸ (N i).subgroupOf (N (i+1)))) :
    ∑ i ∈ S, D i ≤ indices G := by
  suffices aux : ∀ L : Subgroup G, (∀ i ∈ S, N (i+1) ≤ L) → ∑ i ∈ S, D i ≤ indices L by
    exact (aux ⊤ (fun _ _ => le_top)).trans (indices.congr Subgroup.topEquiv).le
  induction S using Finset.induction_on_max with
  | empty =>
    intro L _
    rw [Finset.sum_empty]
    exact Multiset.zero_le _
  | insert i S hmax ih =>
    intro L hL
    have hi : i ∉ S := fun hx => (hmax i hx).false
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) (N i)
      (fun j hj => hm (hmax j hj))
    rw [Finset.sum_insert hi,add_comm]
    apply le_trans _ (indices.normal_mono (hL i (Finset.mem_insert_self _ _)))
    rw [indices.between (hm (Nat.le_succ i))]
    exact add_le_add hs (h i (Finset.mem_insert_self _ _))

theorem submultiset_layers (N : ℕ → Subgroup G) [∀ i, (N i).Normal] (hm : Monotone N)
    (S : Finset ℕ) (r ν : ℕ → ℕ)
    (h : ∀ i ∈ S, r i • ({ν i} : Multiset ℕ) ≤
      indices (N (i+1) ⧸ (N i).subgroupOf (N (i+1)))) :
    ∑ i ∈ S, r i • ({ν i} : Multiset ℕ) ≤ indices G :=
  submultiset_chain N hm S _ h

theorem submultiset_quotient (D : Subgroup G) [D.Normal] {M : Multiset ℕ}
    (h : indices D + M ≤ indices G) : M ≤ indices (G ⧸ D) := by
  rw [indices.quotient D] at h
  exact Multiset.le_of_add_le_add_left h

def bits : Multiset ℕ →+ ℕ where
  toFun M := (M.map (Nat.clog 2)).sum
  map_zero' := by simp
  map_add' _ _ := by rw [Multiset.map_add,Multiset.sum_add]

theorem bits_mono : Monotone bits := by
  intro M L h
  obtain ⟨P,rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [map_add]
  exact Nat.le_add_right _ _

variable {I : Type*} {X : Type u} [Finite X]

theorem bits_sum (S : Finset I) (r ν : I → ℕ) :
    bits (∑ i ∈ S, r i • ({ν i} : Multiset ℕ)) = ∑ i ∈ S, r i * Nat.clog 2 (ν i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul,nsmul_eq_mul]
  change r i * (({ν i} : Multiset ℕ).map (Nat.clog 2)).sum = _
  rw [Multiset.map_singleton,Multiset.sum_singleton]

theorem bits_layers (p : G →* Equiv.Perm X) [Group.IsSolvable p.ker]
    (S : Finset I) (r ν : I → ℕ)
    (h : ∑ i ∈ S, r i • ({ν i} : Multiset ℕ) ≤ indices G) :
    ∑ i ∈ S, r i * Nat.clog 2 (ν i) ≤ 256 * (Nat.card X - 1) := by
  rw [← bits_sum S r ν]
  exact (bits_mono h).trans (bits_solvable_kernel p)

theorem bits_quotient_layers (D : Subgroup G) [D.Normal]
    (p : G ⧸ D →* Equiv.Perm X) [Group.IsSolvable p.ker]
    (S : Finset I) (r ν : I → ℕ)
    (h : indices D + (∑ i ∈ S, r i • ({ν i} : Multiset ℕ)) ≤ indices G) :
    ∑ i ∈ S, r i * Nat.clog 2 (ν i) ≤ 256 * (Nat.card X - 1) :=
  bits_layers p S r ν (submultiset_quotient D h)

end GI.Vector.Source.Permutation
