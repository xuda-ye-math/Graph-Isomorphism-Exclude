module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Search
public import GITheory.Table.Roster

@[expose] public section

/-!
# Numbering the cover

Use a bounded Schreier traversal to number the right cosets. The
ordered representatives are retained for transporting the incidence
lists. Only their cosets, rather than the representatives themselves,
have to round trip through the action.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

open GI.Position.Batches GI.Sift GI.Tables
open scoped Classical

variable {G : Type} [Group G]

structure Deck (G : Type) [Group G] where
  J : Subgroup G
  gens : List G
  generated : listGroup gens = J
  reps : List G
  distinct : (reps.map (atCoset J)).Nodup
  complete : ∀ i, i ∈ reps.map (atCoset J)

namespace Deck

def build [Finite G] (l : List G) (hl : listGroup l = ⊤) (J : Subgroup G)
    (g : List G) (hg : listGroup g = J) (b : ℕ) (hb : J.index ≤ b) : Deck G where
  J := J
  gens := g
  generated := hg
  reps := stages (cosets J) (QuotientGroup.mk 1) l b
  distinct := stages_nodup _ _ _ _
  complete i := by
    obtain ⟨a,rfl⟩ := reaches_coset J i
    rw [List.mem_map]
    by_contra he
    have h := (bounded_iff J l hl b).mpr hb
    rw [← reached_card] at h
    exact h.not_gt (strict_growth _ _ _ (g := a) (hl.symm ▸ Subgroup.mem_top _) b
      (mt (mem_reached _ _ _).mp he))

variable (D : Deck G)

def roster : Roster (cosets D.J) where
  points := D.reps.map (atCoset D.J)
  distinct := D.distinct
  closed _ _ _ := D.complete _

abbrev Index := D.roster.Index
abbrev size := D.roster.points.length
abbrev action := D.roster.action

theorem size_eq : D.size = D.reps.length := List.length_map _

def rep (i : D.Index) := D.reps.get (i.cast D.size_eq)

theorem rep_eq (i : D.Index) : atCoset D.J (D.rep i) = D.roster.atRow i := by
  exact (List.getElem_map (f := atCoset D.J) (l := D.reps) (i := i.val)
    (h := i.isLt)).symm

theorem bijective : Function.Bijective D.roster.atRow := by
  refine ⟨D.roster.injective,fun i => ?_⟩
  obtain ⟨a,rfl⟩ := List.get_of_mem (D.complete i)
  exact ⟨a,rfl⟩

theorem index : D.size = D.J.index :=
  (Nat.card_fin D.size).symm.trans (Nat.card_congr (Equiv.ofBijective _ D.bijective))

theorem trans (i j : D.Index) : ∃ g, D.action.act i g = j := by
  obtain ⟨g,h⟩ := transitive D.J (D.roster.atRow i) (D.roster.atRow j)
  exact ⟨g,D.roster.injective ((D.roster.equivariant i g).trans h)⟩

theorem move_iff (i j : D.Index) (g : G) :
    D.action.act i g = j ↔ D.rep i * g * (D.rep j)⁻¹ ∈ D.J := by
  rw [← D.roster.injective.eq_iff,D.roster.equivariant,← D.rep_eq,← D.rep_eq,move_index]
  exact cosets_iff _ _ _

variable {X : Type} (ρ : RightAction G X) (z : X)

abbrev subset (i : D.Index) := fiber ρ z D.J (D.roster.atRow i)

theorem subset_move (i : D.Index) (x : X) (g : G) :
    ρ.act x g ∈ D.subset ρ z (D.action.act i g) ↔ x ∈ D.subset ρ z i := by
  rw [subset,D.roster.equivariant]
  exact equivariant _ _ _ _ _ _

theorem subset_trans {i : D.Index} {x y : X}
    (hx : x ∈ D.subset ρ z i) (hy : y ∈ D.subset ρ z i) :
    ∃ g ∈ D.action.stabilizer i, ρ.act x g = y := by
  obtain ⟨g,hg,e⟩ := local_transitive ρ z D.J hx hy
  exact ⟨g,D.roster.injective ((D.roster.equivariant i g).trans hg),e⟩

theorem subset_size (i : D.Index) : (D.subset ρ z i).ncard = (ρ.stabilizer z).relIndex D.J :=
  fiber_size _ _ _ _

theorem subset_covers (ht : ∀ x, ∃ g, ρ.act z g = x) (x : X) :
    ∃ i, x ∈ D.subset ρ z i := by
  obtain ⟨i,hi⟩ := covers ρ z D.J ht x
  obtain ⟨j,rfl⟩ := D.bijective.2 i
  exact ⟨j,hi⟩

end Deck

end GI.Auxiliary.SingleExponential.Components.Covering
