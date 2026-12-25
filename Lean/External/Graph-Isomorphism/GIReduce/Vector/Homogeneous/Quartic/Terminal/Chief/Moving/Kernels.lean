module

public import GIReduce.Bound.Height.Factors.Move
public import GITheory.Group.Simple.Permutation

@[expose] public section

/-!
# Recovering the positions of a perfect chief section

For a surjection onto a direct power, the list of simple quotient
kernels is in bijection with the coordinate positions. The bijection
only interprets the list. Its order cannot depend on the chosen
isomorphism with a direct power.
-/

noncomputable section

namespace GI.Height.Compute.Enumeration

open Function

variable {G I T : Type} [Group G] [Finite I] [Group T]
    [IsSimpleGroup T] [Group.IsPerfect T] {n : ℕ}
    (π : G →* (I → T)) (hπ : Surjective π)

def powerCoordinate (j : I) : G →* T :=
  MonoidHom.mk' (fun x => π x j) (fun x y => congrFun (map_mul π x y) j)

include hπ

omit [Finite I] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem powerCoordinate_onto (j : I) : Surjective (powerCoordinate π j) := by
  intro t
  obtain ⟨x,hx⟩ := hπ (fun _ => t)
  exact ⟨x,congrFun hx j⟩

omit [Finite I] [Group.IsPerfect T] in
theorem powerCoordinate_injective : Injective fun j => (powerCoordinate π j).ker := by
  intro j k he
  by_contra h
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  obtain ⟨z,hz,heq⟩ := Simple.factor_value j t
  obtain ⟨x,rfl⟩ := hπ z
  have hk : x ∈ (powerCoordinate π k).ker := Simple.mem_factor.mp hz k (Ne.symm h)
  change (powerCoordinate π j).ker = (powerCoordinate π k).ker at he
  rw [← he] at hk
  exact ht (heq.symm.trans hk)

variable {π} (e : Enumeration π n)

omit [Group.IsPerfect T] in
theorem exists_powerCoordinate (i : e.Index) :
    ∃ j, (powerCoordinate π j).ker = (e.p i).ker := by
  have le : (⨅ j ∈ Set.univ, (powerCoordinate π j).ker) ≤ (e.p i).ker := by
    intro x hx
    apply e.covers i
    exact funext fun j => Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx j) (Set.mem_univ _)
  obtain ⟨j,_,hj⟩ := Simple.factors_kernel (e.p i) (e.onto i) (powerCoordinate π)
    Set.univ Set.finite_univ le
  exact ⟨j,(Simple.kernel_le_iff_eq _ (powerCoordinate_onto π hπ j) _ (e.onto i)).mp hj⟩

def position (i : e.Index) := (e.exists_powerCoordinate hπ i).choose

omit [Group.IsPerfect T] in
theorem position_ker (i : e.Index) :
    (powerCoordinate π (e.position hπ i)).ker = (e.p i).ker :=
  (e.exists_powerCoordinate hπ i).choose_spec

theorem position_bijective : Bijective (e.position hπ) := by
  constructor
  · intro i j h
    apply e.injective
    change (e.p i).ker = (e.p j).ker
    rw [← e.position_ker hπ i,← e.position_ker hπ j,h]
  intro j
  have hk : π.ker ≤ (powerCoordinate π j).ker := fun x hx => congrFun hx j
  obtain ⟨i,f,hf⟩ := e.find _ (powerCoordinate_onto π hπ j) hk
  refine ⟨i,powerCoordinate_injective π hπ ?_⟩
  change (powerCoordinate π _).ker = (powerCoordinate π _).ker
  rw [e.position_ker hπ i]
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← hf,map_eq_one_iff f f.injective]

def powerEquiv : e.Index ≃ I := Equiv.ofBijective _ (e.position_bijective hπ)

theorem coordinate_test (i : e.Index) (x : G) :
    e.p i x = 1 ↔ π x (e.powerEquiv hπ i) = 1 :=
  SetLike.ext_iff.mp (e.position_ker hπ i).symm x

end GI.Height.Compute.Enumeration

