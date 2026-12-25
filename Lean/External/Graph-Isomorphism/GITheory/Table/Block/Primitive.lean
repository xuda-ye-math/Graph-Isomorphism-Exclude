module

public import GITheory.Table.Layer
public import GITheory.Group.Blocks

@[expose] public section

/-!
# Primitive child actions from minimal blocks

A refinement invariant under a block stabilizer extends to all translates
by transport. Two transporters to the chosen block differ by an element of
its stabilizer, so they produce the same refinement. Minimality then rules
out a proper nontrivial refinement inside any one block.
-/

namespace GI.Tables.Layer

variable {G : Type} [Group G] {n m : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (p : Layer ρ σ) (a : Fin m)

def Minimal : Prop :=
  (∃ x y, x ≠ y ∧ p.parent x = p.parent y) ∧
    ∀ r : Setoid (Fin n), ρ.Invariant r →
      (∀ x y, r x y → p.parent x = p.parent y) →
      (∀ x y, r x y → x = y) ∨ (∀ x y, p.parent x = p.parent y → r x y)

theorem child_transitive (h : ρ.Transitive) : (p.children a).action.Transitive := by
  intro i j
  obtain ⟨g, hg⟩ := h ((p.children a).atRow i) ((p.children a).atRow j)
  have he := p.respects ((p.children a).atRow i) g
  rw [hg, p.parent_at, p.parent_at] at he
  exact ⟨⟨g, he.symm⟩, (p.children a).injective (((p.children a).equivariant i _).trans hg)⟩

theorem child_nontrivial (h : ρ.Transitive) (hm : p.Minimal) :
    Nontrivial (p.children a).Index := by
  obtain ⟨x, y, hne, he⟩ := hm.1
  obtain ⟨z, hz⟩ := p.covers a
  obtain ⟨g, hg⟩ := h x z
  have hy : p.parent (ρ.act y g) = a := by
    rw [p.respects, ← he, ← p.respects, hg, hz]
  obtain ⟨i, hi⟩ := p.child_index a hz
  obtain ⟨j, hj⟩ := p.child_index a hy
  refine ⟨⟨i, j, fun e => hne ((ρ.actEquiv g).injective ?_)⟩⟩
  exact hg.trans ((hi.symm.trans (congrArg _ e)).trans hj)

variable (r : Setoid (p.children a).Index)

def extendsTo (x y : Fin n) : Prop :=
  ∃ g i j, ρ.act x g = (p.children a).atRow i ∧
    ρ.act y g = (p.children a).atRow j ∧ r i j

theorem extends_parent {x y : Fin n} (h : p.extendsTo a r x y) :
    p.parent x = p.parent y := by
  obtain ⟨g, i, j, hi, hj, _⟩ := h
  apply (σ.actEquiv g).injective
  rw [RightAction.actEquiv_apply, RightAction.actEquiv_apply, ← p.respects, ← p.respects,
    hi, hj, p.parent_at, p.parent_at]

variable (hr : (p.children a).action.Invariant r)

include hr in
theorem at_children {i j : (p.children a).Index} :
    p.extendsTo a r ((p.children a).atRow i) ((p.children a).atRow j) ↔ r i j := by
  constructor
  · rintro ⟨g, u, v, hu, hv, h⟩
    have he := p.respects ((p.children a).atRow i) g
    rw [hu, p.parent_at, p.parent_at] at he
    let z : σ.stabilizer a := ⟨g, he.symm⟩
    have eu : (p.children a).action.act i z = u :=
      (p.children a).injective (((p.children a).equivariant _ _).trans hu)
    have ev : (p.children a).action.act j z = v :=
      (p.children a).injective (((p.children a).equivariant _ _).trans hv)
    rw [← eu, ← ev] at h
    simpa using hr h z⁻¹
  · intro h
    exact ⟨1, _, _, ρ.act_one _, ρ.act_one _, h⟩

theorem extends_invariant {x y : Fin n} (h : p.extendsTo a r x y) (g : G) :
    p.extendsTo a r (ρ.act x g) (ρ.act y g) := by
  obtain ⟨u, i, j, hi, hj, h⟩ := h
  exact ⟨g⁻¹ * u, i, j, by rw [ρ.act_mul, ρ.act_inv, hi],
    by rw [ρ.act_mul, ρ.act_inv, hj], h⟩

def extension (h : ρ.Transitive) : Setoid (Fin n) where
  r := p.extendsTo a r
  iseqv := by
    constructor
    · intro x
      obtain ⟨y, hy⟩ := p.covers a
      obtain ⟨i, hi⟩ := p.child_index a hy
      obtain ⟨g, hg⟩ := h x y
      exact ⟨g, i, i, hg.trans hi.symm, hg.trans hi.symm, r.refl _⟩
    · rintro _ _ ⟨g, i, j, hi, hj, h⟩
      exact ⟨g, j, i, hj, hi, r.symm h⟩
    · intro x y z hxy hyz
      obtain ⟨g, i, j, hi, hj, hij⟩ := hxy
      have hk := p.extends_invariant a r hyz g
      have he := p.extends_parent a r hk
      rw [hj, p.parent_at] at he
      obtain ⟨k, hz⟩ := p.child_index a he.symm
      rw [hj, ← hz, p.at_children a r hr] at hk
      exact ⟨g, i, k, hi, hz.symm, r.trans hij hk⟩

theorem primitive (h : ρ.Transitive) (hm : p.Minimal) :
    (p.children a).action.Primitive := by
  refine ⟨p.child_transitive a h, p.child_nontrivial a h hm, ?_⟩
  intro s hs
  rcases hm.2 (p.extension a s hs h) (fun _ _ => p.extends_invariant a s)
      (fun _ _ => p.extends_parent a s) with eq | full
  · left
    apply bot_unique
    intro i j hij
    exact (p.children a).injective (eq _ _ ((p.at_children a s hs).mpr hij))
  · right
    exact Setoid.eq_top_iff.mpr fun i j => (p.at_children a s hs).mp
      (full _ _ ((p.parent_at a i).trans (p.parent_at a j).symm))

end GI.Tables.Layer
