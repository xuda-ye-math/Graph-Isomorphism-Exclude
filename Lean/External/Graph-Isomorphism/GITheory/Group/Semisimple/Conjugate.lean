module

public import GITheory.Group.Semisimple.Orders

@[expose] public section

/-!
# Bounding a simple quotient by one conjugacy class

If a subgroup acts transitively on a nonidentity conjugacy class of a
simple group, adjoining one representative to its generators generates
the whole group. For the order estimate it suffices to represent a
cover linearly on a module of small cardinality.
-/

namespace GI.Simple

variable {T H G : Type*} [Group T] [Group H] [Group G] {d a k : ℕ}

/-- The image of `p` is transitive on the conjugacy class of `x`. -/
def ClassTransitive (p : H →* T) (x : T) : Prop :=
  ∀ t : T, ∃ h : H, t * x * t⁻¹ = p h * x * (p h)⁻¹

theorem ClassTransitive.generators [IsSimpleGroup T]
    {p : H →* T} {x : T} (h : ClassTransitive p x) (hx : x ≠ 1)
    {s : List H} (hs : listGroup s = ⊤) :
    listGroup (x :: s.map p) = ⊤ := by
  let U := listGroup (x :: s.map p)
  have hu : x ∈ U := Subgroup.subset_closure (show x ∈ x :: s.map p by simp)
  have hp (g : H) : p g ∈ U := by
    have hl : listGroup (s.map p) ≤ U :=
      (Subgroup.closure_le U).mpr fun y hy =>
        Subgroup.subset_closure (show y ∈ x :: s.map p from List.mem_cons_of_mem x hy)
    rw [listGroup_map,hs] at hl
    exact hl ⟨g,Subgroup.mem_top _,rfl⟩
  have hn : Subgroup.normalClosure ({x} : Set T) = ⊤ := by
    apply Subgroup.normalClosure_normal.eq_bot_or_eq_top.resolve_left
    intro hbot
    have hm := Subgroup.subset_normalClosure (Set.mem_singleton x)
    rw [hbot] at hm
    exact hx hm
  apply top_unique
  rw [← hn]
  apply (Subgroup.closure_le U).mpr
  intro y hy
  obtain ⟨z,hz,hzy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain rfl : z = x := hz
  obtain ⟨t,rfl⟩ := isConj_iff.mp hzy
  obtain ⟨g,hg⟩ := h t
  rw [hg]
  exact U.mul_mem (U.mul_mem (hp g) hu) (U.inv_mem (hp g))

theorem ClassTransitive.small_aut [IsSimpleGroup T] [Finite T]
    {p : H →* T} {x : T} (h : ClassTransitive p x) (hx : x ≠ 1)
    {s : List H} (hs : listGroup s = ⊤) (hl : s.length ≤ k)
    (ho : Nat.card T ≤ (Scales.mk d).P ^ a) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ (a * (k+1)) := by
  rw [pow_mul]
  exact (aut_generators _ (h.generators hx hs) (show (x :: s.map p).length ≤ k + 1 by
    simpa using Nat.add_le_add_right hl 1)).trans (Nat.pow_le_pow_left ho _)

/-- It suffices to cover the class before quotienting the ambient group. -/
theorem ClassTransitive.map {p : H →* G} {x : G} (h : ClassTransitive p x)
    (q : G →* T) (hq : Function.Surjective q) :
    ClassTransitive (q.comp p) (q x) := by
  intro t
  obtain ⟨g,rfl⟩ := hq t
  obtain ⟨z,hz⟩ := h g
  exact ⟨z,by simpa using congrArg q hz⟩

end GI.Simple
