module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Deck

@[expose] public section

/-!
# The incidence list and parent at a numbered cover index

Search once under the local subgroup. Each incidence list is a
translate by its stored representative. The parent is recovered by
applying that same representative to the original parent.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

open GI.Position.Batches GI.Sift GI.Tables
open scoped Classical

variable {G : Type} [Group G]

namespace Deck

variable (D : Deck G) {X Y : Type} (ρ : RightAction G X) (z : X) (σ : RightAction G Y) (w : Y)

def origin (i : D.Index) := σ.act w (D.rep i)

theorem origin_eq (h : D.J ≤ σ.stabilizer w) (i : D.Index) :
    D.origin σ w i = parent D.J σ w (D.roster.atRow i) := by
  rw [← D.rep_eq,parent_at _ _ _ h]
  rfl

theorem origin_move (h : D.J ≤ σ.stabilizer w) (i : D.Index) (g : G) :
    D.origin σ w (D.action.act i g) = σ.act (D.origin σ w i) g := by
  rw [D.origin_eq _ _ h,D.origin_eq _ _ h,D.roster.equivariant,parent_move _ _ _ h]

variable [Fintype X] [DecidableEq X]

abbrev trail := orbitReps ρ z D.gens

def rows (i : D.Index) := (D.trail ρ z).map fun a => ρ.act z (a * D.rep i)

theorem base (x : X) :
    x ∈ (D.trail ρ z).map (ρ.act z) ↔ x ∈ orbit ρ z D.J := by
  rw [List.mem_map]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g,D.generated ▸ orbitReps_inside _ _ _ g hg,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    exact orbitReps_complete _ _ _ (D.generated.symm ▸ hg)

theorem rows_eq (i : D.Index) :
    D.rows ρ z i = ((D.trail ρ z).map (ρ.act z)).map (ρ.actEquiv (D.rep i)) := by
  rw [rows,List.map_map]
  exact List.map_congr_left fun a _ => ρ.act_mul _ a _

theorem nodup (i : D.Index) : (D.rows ρ z i).Nodup := by
  rw [D.rows_eq]
  exact (stages_nodup ρ z D.gens _).map (ρ.actEquiv _).injective

theorem mem_rows (i : D.Index) (x : X) : x ∈ D.rows ρ z i ↔ x ∈ D.subset ρ z i := by
  rw [D.rows_eq,List.mem_map,subset,← D.rep_eq,translate]
  exact exists_congr fun y => and_congr_left' (D.base ρ z y)

theorem length (i : D.Index) : (D.rows ρ z i).length = (ρ.stabilizer z).relIndex D.J := by
  have h : ((D.rows ρ z i).toFinset : Set X) = D.subset ρ z i := by
    ext x
    exact List.mem_toFinset.trans (D.mem_rows ρ z i x)
  rw [← D.subset_size ρ z i,← h,Set.ncard_coe_finset,List.toFinset_card_of_nodup (D.nodup _ _ _)]

theorem row_origin (c : X → Y) (hc : ∀ x g, c (ρ.act x g) = σ.act (c x) g)
    (h : D.J ≤ σ.stabilizer (c z)) (i : D.Index) {x : X} (hx : x ∈ D.rows ρ z i) :
    c x = D.origin σ (c z) i := by
  rw [D.origin_eq _ _ h]
  exact same_parent ρ z D.J σ c hc h ((D.mem_rows ρ z i x).mp hx)

end Deck

end GI.Auxiliary.SingleExponential.Components.Covering
