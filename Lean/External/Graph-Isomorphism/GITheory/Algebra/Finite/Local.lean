module

public import GITheory.Table.BoundedSchreier

@[expose] public section

/-!
# Successive point constraints with bounded local orbits

A series of point comparisons may live on an exponentially large domain.
Only the orbit of the current source point under the previous source
stabilizers needs to be small.
-/

namespace GI.FiniteAlgebra.Transport

variable {G Y : Type*} [Group G] (ρ : RightAction G Y)

def Hits (ps : List (Y × Y)) (g : G) : Prop :=
  ∀ z ∈ ps, ρ.act z.1 g = z.2

def Fixes (K : Subgroup G) (ps : List (Y × Y)) : Prop :=
  ∀ g ∈ K, ∀ z ∈ ps, ρ.act z.1 g = z.1

def Small (B : ℕ) (K : Subgroup G) (x : Y) : Prop :=
  ∀ s : Finset Y, (∀ y ∈ s, ∃ g ∈ K, ρ.act x g = y) → s.card ≤ B

def Local (B : ℕ) (K : Subgroup G) : List (Y × Y) → Prop
  | [] => True
  | z :: zs => Small ρ B K z.1 ∧ Local B (K ⊓ ρ.stabilizer z.1) zs

variable {ρ} {K L : Subgroup G} {B : ℕ} {x : Y} {ps qs : List (Y × Y)}

theorem Small.fixed (hb : 1 ≤ B) (h : ∀ g ∈ K, ρ.act x g = x) : Small ρ B K x := by
  classical
  intro s hs
  have ht : s ⊆ {x} := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := hs y hy
    exact Finset.mem_singleton.mpr (h g hg)
  exact (Finset.card_le_card ht).trans (by rwa [Finset.card_singleton])

theorem Small.representatives [DecidableEq Y] {s : List G} (h : Small ρ B (listGroup s) x) :
    ∃ R, Tables.Bounded.representatives ρ x s B = some R := by
  apply Tables.Bounded.representatives_complete
  intro n
  rw [← Sift.reached_card]
  apply h
  intro y hy
  obtain ⟨g,hg,rfl⟩ := (Sift.mem_reached _ _ _).mp hy
  exact ⟨g, Sift.stages_inside _ _ _ _ g hg, rfl⟩

theorem Fixes.mono (h : Fixes ρ K ps) (hle : L ≤ K) : Fixes ρ L ps :=
  fun g hg => h g (hle hg)

theorem Local.append (hp : Local ρ B K ps)
    (hq : ∀ L ≤ K, Fixes ρ L ps → Local ρ B L qs) :
    Local ρ B K (ps ++ qs) := by
  induction ps generalizing K with
  | nil => exact hq K le_rfl (by simp [Fixes])
  | cons z ps ih =>
    rw [Local] at hp
    rw [List.cons_append, Local]
    refine ⟨hp.1, ih hp.2 ?_⟩
    intro L hl h
    apply hq L (hl.trans inf_le_left)
    intro g hg w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (hl hg).2
    · exact h g hg w hw

theorem Hits.append (g : G) : Hits ρ (ps ++ qs) g ↔ Hits ρ ps g ∧ Hits ρ qs g := by
  simp [Hits, or_imp, forall_and]

theorem Hits.cons (g : G) (z : Y × Y) :
    Hits ρ (z :: ps) g ↔ ρ.act z.1 g = z.2 ∧ Hits ρ ps g := by
  simp [Hits]

end GI.FiniteAlgebra.Transport
