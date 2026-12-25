module

public import GITheory.LogSquared.Positions.MoveCFSG

@[expose] public section

/-!
# Price a moving module by its permutation degree and an independent order bound
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement

theorem interpolate {l c m a s r : ℕ} (hp : l ≤ c*m^2*a) (ha : a ≤ s)
    (hr : l ≤ r^2) : l ≤ c*s*r*m := by
  by_cases hl : l = 0
  · simp [hl]
  have h : l ≤ c*s*m^2 := hp.trans ((Nat.mul_le_mul_left _ ha).trans_eq (by ring))
  have hpos : 0 < c*s := Nat.pos_of_mul_pos_right ((Nat.pos_of_ne_zero hl).trans_le h)
  apply Nat.mul_self_le_mul_self_iff.mp
  calc
    _ ≤ c*s*m^2*r^2 := Nat.mul_le_mul h hr
    _ ≤ c*s*(c*s*m^2*r^2) := Nat.le_mul_of_pos_left _ hpos
    _ = _ := by ring

open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

variable {n : ℕ} (A : Flag ρ Y n) {I : Type} [Fintype I] (B : I → Subgroup G)

variable {T : I → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    [∀ i, Group.IsPerfect (T i)] (p : Y →* ∀ i, T i) [Group.IsSolvable p.ker]
    (hp : Surjective p) [∀ i, Group.IsPerfect (B i)] (hb : ∀ i, B i ≤ Y)
    (ha : SimpleFlag ρ Y A)

open RankLayer
variable [Finite E] [Finite V] [∀ i, Finite (T i)] (main : CFSG)
    (hc : ∀ i, pureAt p i ((B i).subgroupOf Y))
    (hn : ∀ i, ¬ (B i).subgroupOf Y ≤ (coord p i).ker)
    {b : ℕ} (hs : ∀ i, ∃ s : List G, listGroup s = B i ∧ s.length ≤ b)
    (F : I → Finset I) (ht : Permutes Y B p F) (he : ∀ i, ∀ x ∈ F i, axisBits T x = axisBits T i)
include hp hb main hc hs

variable {J : Type} [Fintype J] (r : J ↪ I)


variable {X : Type} [Finite X] (u : G →* Equiv.Perm X)
    (hu : u.ker ≤ ρ.vectors.toPerm.ker) {s : ℕ} (hx : Nat.card X ≤ 2^s)
include hu hx

omit main hs [Fintype I] [Finite E] in
theorem active_degree (i : I) (hi : amount ρ (B i) ≠ 0) :
    axisBits T i ≤ s := by
  have : FiniteDimensional E V := Module.Finite.of_finite
  have := perfect_inside Y (hb i)
  have he : ¬ (B i).subgroupOf Y ≤ (u.comp Y.subtype).ker := by
    intro h
    apply hi
    apply (trivial_iff ρ _).mpr
    intro x hmem
    exact (Test.ker_iff _ x).mp (hu (h (show (⟨x,hb i hmem⟩ : Y) ∈ (B i).subgroupOf Y from hmem)))
  exact Nat.clog_le_of_le_pow ((RankThrough.degree _ _ (coord_surjective hp i)
    (survives p i hp _ (hc i) _ he)).trans hx)

theorem first_light (L : J → ℕ) {c t : ℕ}
    (hd : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint (fun j => F (r j)))
    (hg : ∀ j, ∀ i ∈ F (r j), ∃ g : G, B i = (B (r j)).map (MulAut.conj g).toMonoidHom)
    (hl : ∀ j, L j ≤ c * (F (r j)).card^2 * axisBits T (r j)) (hw : ∀ j, L j ≤ t^2) :
    ∑ j, L j * amount ρ (B (r j)) ≤
      c*s*t * (2*b*((Nat.clog 2 (finrank E V)*exponent) * finrank E V)) := by
  classical
  have h := Finset.sum_le_sum_of_subset (f := fun i => amount ρ (B i))
    (Finset.subset_univ (Finset.univ.biUnion (fun j => F (r j))))
  rw [Finset.sum_biUnion hd] at h
  refine le_trans ?_ (Nat.mul_le_mul_left _ (h.trans (all_blocks ρ Y B p hp hb main hc hs)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : amount ρ (B (r j)) = 0
  · simp [hj]
  have he : ∑ i ∈ F (r j), amount ρ (B i) = (F (r j)).card * amount ρ (B (r j)) := by
    trans ∑ _i ∈ F (r j), amount ρ (B (r j))
    · apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨g,hg'⟩ := hg j i hi
      rw [hg',conj_eq]
    rw [Finset.sum_const,smul_eq_mul]
  rw [he,← mul_assoc]
  exact Nat.mul_le_mul_right _ (interpolate (hl j)
    (active_degree ρ Y B p hp hb hc u hu hx (r j) hj) (hw j))

end Movement

end GI.LogSquared.Positions
end

