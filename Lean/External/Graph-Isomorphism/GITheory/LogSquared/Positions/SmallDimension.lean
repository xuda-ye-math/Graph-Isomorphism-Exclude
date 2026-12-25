module

public import GITheory.LogSquared.Positions.Separation

@[expose] public section

/-!
# Separation with no tuple hypothesis when each local dimension is at most fourteen
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module


theorem tuple_of_dimension {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {n : ℕ} (h : finrank E V ≤ n) : TupleTest n E V := by
  intro H T _ _ _ _ _ ρ p _ hk
  let b := Module.finBasis E V
  obtain ⟨t,ht⟩ := exists_ne (1 : T)
  refine ⟨(List.finRange _).map b,by simpa using h,t,?_⟩
  intro g hg he
  have hρ : ρ.act g = LinearMap.id := b.ext fun i =>
    hg _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  exact ht (he.symm.trans (hk g fun x => LinearMap.congr_fun hρ x))

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

def Faithful : Prop := ∀ g : G, (∀ i v, (A.action i).act g v = v) → g = 1

theorem central_of_faithful (hf : A.Faithful) : A.Central := by
  intro g hg
  rw [hf g hg]
  exact (Subgroup.center G).one_mem

theorem small_tuple (hd : ∀ i, finrank (A.E i) (A.V i) ≤ 14) : A.Fourteen :=
  fun i => tuple_of_dimension (hd i)

open GI.Position
variable [Fintype I] [Finite G] {r : ℕ} (Y : Subgroup G) [Group.IsPerfect Y]
    (hm : A.movement Y ≤ 4*r) (hc : A.Central)

include hm hc in
theorem separate_small (hd : ∀ i, finrank (A.E i) (A.V i) ≤ 14)
    {R : Type} [Ring R] [Finite R] (D : UnitSection G R)
    (h : ∀ x, A.allowed r 14 x → ∀ y ∈ Y, (D.s y : R) ∈ D.span (A.row x)) :
    ∀ y ∈ Y, ∃ u : D.Bˣ, (D.s y : R) = ((u : D.B) : R) :=
  A.frame_separation Y hm hc (A.small_tuple hd) D h

end Named

end GI.LogSquared.Positions
end

