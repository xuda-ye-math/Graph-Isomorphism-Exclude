module

public import GIReduce.Bound.Ordinary.Elementary.SlotBound

@[expose] public section

/-!
# Two source orbits detecting a product of simple factors

Use a nonempty set of nonzero operators. Each normal subgroup visible in
the product must take every such operator to another one by a difference.
Apply the two orbit flags directly to this predicate. This avoids choosing
an absolutely simple constituent of an external tensor product.
-/

namespace GI.Vector.Source

open GI.FiniteAlgebra GI.Vector.Affine GI.Abelian.Types GI.Simple Module

variable {p : ℕ} [Fact p.Prime] {H G V X T : Type} [Group H] [Group G] [Group T]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : LinearRight (ZMod p) G V}

structure Detects (ρ : LinearRight (ZMod p) G V) (f : G →* T) where
  tests : Set (End (ZMod p) V)
  exists_test : tests.Nonempty
  nonzero : ∀ A ∈ tests, A ≠ 0
  difference : ∀ K : Subgroup G, K.Normal → ¬ K ≤ f.ker → ∀ A ∈ tests,
    ∃ g ∈ K, ρ.onEnd.act g A - A ∈ tests

namespace Origin

private theorem firstChange (P : List X → Prop) (r : List X) (hn : ¬ P []) (hr : P r) :
    ∃ x l, ¬ P l ∧ P (x::l) := by
  induction r with
  | nil => exact (hn hr).elim
  | cons x l ih =>
    by_cases h : P l
    · exact ih h
    exact ⟨x,l,h,hr⟩

variable (S : Origin H ρ) (π : H →* Equiv.Perm X) [Finite X] (hπ : Function.Injective π)

include hπ in
theorem detect_pair {f : G →* T} (D : Detects ρ f) :
    ∃ x y, (S.atPoint π x).ker ⊓ (S.atPoint π y).ker ≤ (f.comp S.target).ker := by
  classical
  let := Fintype.ofFinite X
  let r := (Finset.univ : Finset X).toList
  have hr (x : X) : x ∈ r := by simp [r]
  let A : Submodule (ZMod p) (End (ZMod p) V) := ⊤
  have ha : StableOn ρ.onEnd ⊤ A := fun _ _ _ _ => Submodule.mem_top
  let found := fun (U : Submodule (ZMod p) (End (ZMod p) V)) => ∃ B ∈ D.tests, B ∈ U
  have hi : ¬ found (S.domain π A []) := by
    rintro ⟨B,hB,_,hb⟩
    apply D.nonzero B hB
    exact LinearMap.ext fun v => hb _ ((S.initial π).ge (Submodule.mem_top (x := v)))
  have he : found (S.domain π A r) := by
    obtain ⟨B,hB⟩ := D.exists_test
    refine ⟨B,hB,Submodule.mem_top,?_⟩
    intro v hv
    rw [S.terminal π hπ r hr,Submodule.mem_bot] at hv
    rw [hv,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨x,l,hl,B,hB,hb⟩ := firstChange (fun l => found (S.domain π A l)) r hi he
  have he' : ¬ found (S.block π A x l r) := by
    rintro ⟨Z,hZ,⟨hz,_⟩,hf⟩
    exact hl ⟨Z,hZ,hz,fun v hv => (S.terminal π hπ r hr).le (hf v hv)⟩
  have hi' : found (S.block π A x l []) :=
    ⟨B,hB,hb,fun _ _ => (S.initial π).ge Submodule.mem_top⟩
  obtain ⟨y,m,hm,hy⟩ := firstChange (fun m => ¬ found (S.block π A x l m)) r
    (not_not.mpr hi') he'
  obtain ⟨Z,hZ,hz⟩ := not_not.mp hm
  refine ⟨x,y,?_⟩
  let K := (S.atPoint π x).ker ⊓ (S.atPoint π y).ker
  have hn : (K.map S.target).Normal := (inferInstance : K.Normal).map _ S.surjective
  intro g hg
  by_contra bad
  have hk : ¬ K.map S.target ≤ f.ker :=
    fun h => bad (show S.target g ∈ f.ker from h ⟨g,hg,rfl⟩)
  obtain ⟨_,⟨v,hv,rfl⟩,hw⟩ := D.difference _ hn hk Z hZ
  exact hy ⟨_,hw,S.invisible π A ha x y l m v hv.1 hv.2 Z hz⟩

include S hπ in
theorem detect_index {I : Type} [Fintype I] {B : I → Type} [∀ i, Group (B i)]
    [∀ i, Finite (B i)] [∀ i, IsSimpleGroup (B i)] [∀ i, Group.IsPerfect (B i)]
    {f : G →* ∀ i, B i} (hf : Function.Surjective f) (D : Detects ρ f)
    {c : ℕ} (hc : 1 ≤ c) (ho : OuterSections c) :
    ∏ i, minIndex (B i) ≤ Nat.card X ^ (4*c) := by
  obtain ⟨x,y,h⟩ := S.detect_pair π hπ D
  rw [show 4*c = 2*c + 2*c by omega,Nat.pow_add]
  exact (two_images hc ho (S.atPoint π x) (S.atPoint π y) (S.transitive π x)
    (S.transitive π y) _ (hf.comp S.surjective) h).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left (S.orbit_size π x) _)
        (Nat.pow_le_pow_left (S.orbit_size π y) _))

end Origin
end GI.Vector.Source
