module

public import GIReduce.Bound.Ordinary.Elementary.FlagSource

@[expose] public section

/-!
# Detection on the last nonzero term of the filtration

If a quotient is detected on every nonzero invariant subspace, it
survives on one transitive orbit of the ambient permutation action.
This criterion also applies after restriction to any subgroup.
-/

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra GI.Vector.Affine

variable {p : ℕ} [Fact p.Prime] {H G V X : Type} [Group H] [Group G]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : LinearRight (ZMod p) G V}
    (S : Origin H ρ) (π : H →* Equiv.Perm X)

theorem last_nonzero [Nontrivial V] (l : List X) (hl : S.flag π l = ⊥) :
    ∃ x m, S.flag π m ≠ ⊥ ∧ S.flag π (x::m) = ⊥ := by
  induction l with
  | nil => exact (top_ne_bot ((S.initial π).symm.trans hl)).elim
  | cons x l ih =>
    by_cases h : S.flag π l = ⊥
    · exact ih h
    exact ⟨x,l,h,hl⟩

theorem one_orbit [Finite X] [Nontrivial V] {T : Type} [Group T]
    (hπ : Function.Injective π) (f : G →* T)
    (hf : ∀ W : Submodule (ZMod p) V, W ≠ ⊥ → StableOn ρ ⊤ W →
      ∀ g : G, (∀ v ∈ W, ρ.act g v = v) → f g = 1) :
    ∃ x, (S.atPoint π x).ker ≤ (f.comp S.target).ker := by
  classical
  let := Fintype.ofFinite X
  let r := (Finset.univ : Finset X).toList
  have hr (x : X) : x ∈ r := by simp [r]
  obtain ⟨x,l,hl,hx⟩ := S.last_nonzero π r (S.terminal π hπ r hr)
  refine ⟨x,fun g hg => hf _ hl (S.stable π l) (S.target g) ?_⟩
  exact fun v hv => sub_eq_zero.mp (hx.le (S.difference π l x g hg v hv))

def along (ρ : LinearRight (ZMod p) G V) (D : Subgroup G) : LinearRight (ZMod p) D V where
  act g := ρ.act g.val
  act_one := ρ.act_one
  act_mul g h := ρ.act_mul g.val h.val

def subgroup (D : Subgroup G) : Origin H (along ρ D) :=
  S.pull _ D.subtype LinearMap.id Function.surjective_id (fun _ _ => rfl)

theorem one_orbit_subgroup [Finite X] [Nontrivial V] {T : Type} [Group T]
    (hπ : Function.Injective π) (D : Subgroup G) (f : D →* T)
    (hf : ∀ W : Submodule (ZMod p) V, W ≠ ⊥ → StableOn ρ D W →
      ∀ g : D, (∀ v ∈ W, ρ.act g.val v = v) → f g = 1) :
    ∃ x, ((S.subgroup D).atPoint π x).ker ≤ (f.comp (S.subgroup D).target).ker := by
  apply (S.subgroup D).one_orbit π hπ f
  intro W hn hw
  exact hf W hn fun g hg => hw ⟨g,hg⟩ (Subgroup.mem_top _)

end GI.Vector.Source.Origin
