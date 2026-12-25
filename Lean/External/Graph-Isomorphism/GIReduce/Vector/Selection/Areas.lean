module

public import GIReduce.Vector.Selection.Centers
public import GIReduce.Vector.Selection.Orbit

@[expose] public section

/-!
# A disjoint family of primitive hierarchies

The union of the orbit rosters numbers the original points exactly once.
The auxiliary root has one child per orbit and a trivial permutation
action, irrespective of the number of orbits.
-/

namespace GI.Selection

open GI.Tables GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] [Fintype X] (ρ : RightAction G X)
    (gs : List G) (hg : listGroup gs = ⊤) (dom : Domain X)

def locate (u : Σ i, (row ρ gs hg dom i).Index) : X := (row ρ gs hg dom u.1).atRow u.2

theorem at_area (i : Id ρ gs hg dom) (j : (row ρ gs hg dom i).Index) :
    (row ρ gs hg dom i).atRow j ∈ area ρ gs hg dom i :=
  List.mem_toFinset.mpr ((row ρ gs hg dom i).atRow_mem j)

theorem locate_bijective : Function.Bijective (locate ρ gs hg dom) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    change (row ρ gs hg dom i).atRow x = (row ρ gs hg dom j).atRow y at e
    have hi := tag_eq ρ gs hg _ _ (at_area ρ gs hg dom i x)
    have hj := tag_eq ρ gs hg _ _ (at_area ρ gs hg dom j y)
    rw [e] at hi
    obtain rfl := areas_injective ρ gs hg dom (show area ρ gs hg dom i = area ρ gs hg dom j from hi.symm.trans hj)
    rw [(row ρ gs hg dom i).injective e]
  · intro x
    obtain ⟨i,hx⟩ := all_areas ρ gs hg dom x
    obtain ⟨j,hj⟩ := List.get_of_mem (List.mem_toFinset.mp hx)
    exact ⟨⟨i,j⟩,hj⟩

theorem sum_lengths :
    (∑ i : Id ρ gs hg dom, (row ρ gs hg dom i).points.length) = Fintype.card X := by
  simpa only [Fintype.card_sigma,Roster.Index,Fintype.card_fin] using
    Fintype.card_congr (Equiv.ofBijective _ (locate_bijective ρ gs hg dom))

theorem row_pos (i : Id ρ gs hg dom) : 1 ≤ (row ρ gs hg dom i).points.length :=
  List.length_pos_of_mem (Roster.center _ _ _ _)

theorem centers_length : (centers ρ gs hg dom).length ≤ Fintype.card X := by
  have he := (Finset.sum_le_sum (s := Finset.univ) fun i _ => row_pos ρ gs hg dom i).trans_eq
    (sum_lengths ρ gs hg dom)
  simpa [Id] using he

def root : Site ρ where
  arity := (centers ρ gs hg dom).length
  stab := ⊤
  children := area ρ gs hg dom
  moves := ⟨fun i _ => i,fun _ => rfl,fun _ _ _ => rfl⟩
  equivariant _ g := (tag_stable ρ gs hg _ g.val).symm

theorem root_closed : Closed [root ρ gs hg dom] := by
  intro v hv g
  obtain rfl := List.mem_singleton.mp hv
  exact ⟨_,List.mem_singleton_self _,fun i => ⟨i,(tag_stable ρ gs hg _ g).symm⟩⟩

theorem root_price [Nonempty X] (d : ℕ) : Priced d (Fintype.card X) (root ρ gs hg dom) := by
  constructor
  · change (⊤ : Subgroup G).index ≤ _
    rw [Subgroup.index_top]
    exact Fintype.card_pos
  · intro _
    have he : (root ρ gs hg dom).moves.toPerm.range = ⊥ :=
      eq_bot_iff.mpr (by rintro _ ⟨g,rfl⟩; exact Subgroup.mem_bot.mpr (Equiv.Perm.ext fun _ => rfl))
    rw [he,Subgroup.card_bot]
    exact Nat.one_le_pow _ _ (by decide)

def leaves (i : Id ρ gs hg dom) : Labels ρ (row ρ gs hg dom i).action where
  cell j := {(row ρ gs hg dom i).atRow j}
  moves j g := by rw [(row ρ gs hg dom i).equivariant,act_singleton]

theorem leaves_total (i : Id ρ gs hg dom) :
    (leaves ρ gs hg dom i).total = area ρ gs hg dom i := by
  ext x
  simp only [Labels.mem_total,leaves,Finset.mem_singleton,area,List.mem_toFinset]
  exact ⟨fun ⟨j,h⟩ => h.symm ▸ (row ρ gs hg dom i).atRow_mem j,fun h => by
    obtain ⟨j,rfl⟩ := List.get_of_mem h
    exact ⟨j,rfl⟩⟩

end GI.Selection
