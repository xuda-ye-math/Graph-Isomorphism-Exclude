module

public import GIReduce.Bound.Height.Factors.Distinct
public import GIReduce.Bound.Height.Parts

@[expose] public section

/-!
# Numbering the simple projections of a represented finite group

No kernel is repeated. The enumeration is complete up to relabeling
the target. Its executable maps act on lifts in the permutation
cover. The descended maps are used only for mathematical statements
about the represented group.
-/

namespace GI.Height.Compute

open Service Function Subgroup Vector.Affine.Search

variable {G H T X : Type} [Group G] [Group H] [Group T] {n : ℕ}

structure Enumeration (π : G →* H) (n : ℕ) where
  maps : List (Projection G n)
  short : maps.length ≤ n ^ 2
  above : ∀ y ∈ maps, π.ker ≤ y.p.ker
  distinct : Injective fun i => (maps.get i).p.ker
  complete : ∀ {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (p : G →* T), Surjective p → π.ker ≤ p.ker → ∃ y ∈ maps, y.Equivalent p

def enumerate [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (π : G →* H) (B : Node G (Fintype.card X)) (hB : B.group = π.ker) :
    Enumeration π (Fintype.card X) where
  maps := simpleMaps D s hs B
  short := simpleMaps_length _ _ _ _
  above _ hy := hB.ge.trans (simpleMaps_sound _ _ _ _ hy)
  distinct := simpleMaps_injective _ _ _ _
  complete p hp h := simpleMaps_complete _ _ _ _ p hp (hB.le.trans h)

namespace Run

def enumerate [Finite H] [Fintype X] [DecidableEq X] [DecidableEq G] {π : G →* H}
    (t : Run π (Fintype.card X)) (D : Domain G X) (k : List G)
    (hk : listGroup k = π.ker) : Enumeration t.projection (Fintype.card X) :=
  let E := D.restrict t.witness.group
  let B := t.low D k hk
  { maps := simpleMaps E t.roots t.roots_eq B
    short := simpleMaps_length _ _ _ _
    above := fun _ hy => t.projection_kernel.le.trans (simpleMaps_sound _ _ _ _ hy)
    distinct := simpleMaps_injective _ _ _ _
    complete := fun p hp h => simpleMaps_complete E _ _ B p hp
      (t.projection_kernel.ge.trans h) }

end Run

namespace Enumeration

variable {π : G →* H} (e : Enumeration π n)

abbrev Index := Fin e.maps.length

def item (i : e.Index) := e.maps.get i

abbrev target (i : e.Index) := (e.item i).T
abbrev p (i : e.Index) := (e.item i).p

theorem onto (i : e.Index) : Surjective (e.p i) := (e.item i).onto

theorem covers (i : e.Index) : π.ker ≤ (e.p i).ker :=
  e.above _ (List.get_mem _ i)

theorem injective : Injective fun i => (e.p i).ker := e.distinct

theorem find [IsSimpleGroup T] [Group.IsPerfect T] (q : G →* T)
    (hq : Surjective q) (hk : π.ker ≤ q.ker) : ∃ i, (e.item i).Equivalent q := by
  obtain ⟨y,hy,he⟩ := e.complete q hq hk
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  exact ⟨i,he⟩

variable (hπ : Surjective π)

noncomputable def coordinate (i : e.Index) : H →* e.target i :=
  (Simple.descend π hπ (e.p i) (e.covers i)).choose

theorem coordinate_apply (i : e.Index) (x : G) : e.coordinate hπ i (π x) = e.p i x :=
  (Simple.descend π hπ (e.p i) (e.covers i)).choose_spec _

theorem coordinate_onto (i : e.Index) : Surjective (e.coordinate hπ i) := by
  intro t
  obtain ⟨x,rfl⟩ := e.onto i t
  exact ⟨π x,e.coordinate_apply hπ i x⟩

theorem coordinate_distinct : Injective fun i => (e.coordinate hπ i).ker := by
  intro i k he
  change (e.coordinate hπ i).ker = (e.coordinate hπ k).ker at he
  apply e.injective
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← e.coordinate_apply hπ,← e.coordinate_apply hπ,
    ← MonoidHom.mem_ker,he,MonoidHom.mem_ker]

theorem coordinate_complete [IsSimpleGroup T] [Group.IsPerfect T]
    (q : H →* T) (hq : Surjective q) :
    ∃ i, ∃ f : e.target i ≃* T, ∀ x, f (e.coordinate hπ i x) = q x := by
  obtain ⟨i,f,hf⟩ := e.find (q.comp π) (hq.comp hπ) (fun x hx => MonoidHom.mem_ker.mpr
    (by rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]))
  refine ⟨i,f,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hπ y
  rw [e.coordinate_apply]
  exact hf x

end Enumeration
end GI.Height.Compute


