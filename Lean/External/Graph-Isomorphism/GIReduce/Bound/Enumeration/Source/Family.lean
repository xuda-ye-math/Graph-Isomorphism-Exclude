module

public import GIReduce.Bound.Enumeration.Source.Tests

@[expose] public section

/-!
# Products of tests from distinct factors

The unused matrix algebras commute with the product. An isolated
difference on any used factor changes only its own entry. At the full
index set one may take this difference inside any visible normal subgroup.
-/

namespace GI.Vector.Source.FactorTests

open GI.FiniteAlgebra Module

variable {p : ℕ} [Fact p.Prime] {I G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] {T : I → Type} [∀ i, Group (T i)]
    {A : I → Type} [∀ i, Ring (A i)]
    {ρ : LinearRight (ZMod p) G V} {f : G →* ∀ i, T i}
    {φ : ∀ i, A i →+* End (ZMod p) V}

private theorem multiply (g : G) (x y : End (ZMod p) V) :
    ρ.onEnd.act g (x*y) = ρ.onEnd.act g x * ρ.onEnd.act g y := by
  simp only [ρ.onEnd_eq,map_mul]

variable (a : Actions ρ f φ) (hf : Function.Surjective f)
    [∀ i, Group.IsPerfect (T i)] [∀ i, IsSimpleRing (A i)]

include a hf in
theorem extend [DecidableEq I] {s : Finset I} (t : Tests ρ f φ s) (i : I) (hi : i ∉ s) :
    Nonempty (Tests ρ f φ (insert i s)) := by
  let u := {z | ∃ x ∈ localTest ρ φ i, ∃ y ∈ t.tests, x*y = z}
  refine ⟨⟨u,?_,?_,?_,?_,?_⟩⟩
  · obtain ⟨x,hx,hm⟩ := a.moves i
    obtain ⟨y,hy⟩ := t.exists_test
    exact ⟨x*y,x,⟨hx,hm⟩,y,hy,rfl⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact product_ne (φ i) hx.1 (fun b => t.commute i hi b y hy)
      (local_nonzero ρ φ hx) (t.nonzero y hy)
  · rintro j hj b _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨c,rfl⟩ := hx.1
    rw [← mul_assoc, a.commute j i (fun he => hj (he ▸ Finset.mem_insert_self _ _)),
      mul_assoc, t.commute j (fun h => hj (Finset.mem_insert_of_mem h)) b y hy, mul_assoc]
  · rintro g hg _ ⟨x,hx,y,hy,rfl⟩
    rw [multiply, a.kernel i g (hg i (Finset.mem_insert_self _ _)) x hx.1,
      t.fixed g (fun j hj => hg j (Finset.mem_insert_of_mem hj)) y hy]
  · rintro j hj _ ⟨x,hx,y,hy,rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨g,hg,hd⟩ := local_difference a hf j hx
      have hy' := t.fixed g (fun k hk => (mem_isolated f j g).mp hg k
        (fun e => hi (e ▸ hk))) y hy
      refine ⟨g,hg,_,hd,y,hy,?_⟩
      rw [multiply,hy',sub_mul]
    · obtain ⟨g,hg,hd⟩ := t.difference j hj y hy
      have hx' := a.kernel i g ((mem_isolated f j g).mp hg i
        (fun e => hi (e ▸ hj))) x hx.1
      refine ⟨g,hg,x,hx,_,hd,?_⟩
      rw [multiply,hx',mul_sub]

variable [Nontrivial V]

include a hf in
theorem all_tests (s : Finset I) : Nonempty (Tests ρ f φ s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨{1}, ⟨1,rfl⟩, ?_, ?_, ?_, ?_⟩⟩
    · rintro x (rfl : x = 1)
      exact one_ne_zero
    · rintro j _ b x (rfl : x = 1)
      rw [one_mul,mul_one]
    · rintro g _ x (rfl : x = 1)
      rw [ρ.onEnd_eq,map_one]
    · intro j hj
      exact (Finset.notMem_empty j hj).elim
  | @insert i s hi ih => exact extend a hf ih.some i hi

include a hf in
theorem detector [Fintype I] [∀ i, IsSimpleGroup (T i)] : Nonempty (Detects ρ f) := by
  obtain ⟨t⟩ := all_tests a hf Finset.univ
  refine ⟨⟨t.tests,t.exists_test,t.nonzero,?_⟩⟩
  intro K hn hk x hx
  obtain ⟨i,hfull⟩ := visible hf K hn hk
  obtain ⟨g,hg,hd⟩ := t.difference i (Finset.mem_univ _) x hx
  obtain ⟨w,hw,hw',he⟩ := hfull (f g i)
  have heq : f w = f g := by
    funext j
    by_cases hj : j = i
    · exact hj ▸ he
    · rw [(mem_isolated f i w).mp hw' j hj,(mem_isolated f i g).mp hg j hj]
  refine ⟨w,hw,?_⟩
  have ker (v : G) (hv : f v = 1) :=
    t.fixed v (by intro j _; rw [hv]; rfl) x hx
  rwa [agree ρ.onEnd f x ker heq]

end GI.Vector.Source.FactorTests
