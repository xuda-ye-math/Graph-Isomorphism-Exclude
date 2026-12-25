module

public import GITheory.Vector.Selection.Stabilizer
public import GITheory.Table.Subset.Choices

@[expose] public section

/-!
# A parent and its child blocks in a fixed hierarchy

The active positions may be a small part of an old block. The parent
action only has to permute the original child blocks. The current
subgroup separately preserves the active set.
-/

namespace GI.Selection

open GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}

structure Site (ρ : RightAction G X) where
  arity : ℕ
  stab : Subgroup G
  children : Fin arity → Finset X
  moves : RightAction stab (Fin arity)
  equivariant : ∀ i g, children (moves.act i g) = (action ρ).act (children i) g.val

def Stable (ρ : RightAction G X) (K : Subgroup G) (E : Finset X) :=
  ∀ g ∈ K, (action ρ).act E g = E

namespace Site

variable (v : Site ρ) (E : Finset X)

def portion (S : Finset (Fin v.arity)) : Finset X := E ∩ S.biUnion v.children

theorem mem_portion (S : Finset (Fin v.arity)) (x : X) :
    x ∈ v.portion E S ↔ x ∈ E ∧ ∃ i ∈ S, x ∈ v.children i := by
  rw [portion,Finset.mem_inter,Finset.mem_biUnion]

theorem portion_act (S : Finset (Fin v.arity)) (g : v.stab) :
    (action ρ).act (v.portion E S) g.val =
      v.portion ((action ρ).act E g.val) ((action v.moves).act S g) := by
  ext x
  rw [mem_act,v.mem_portion]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨he,i,hi,hiy⟩ := (v.mem_portion _ _ _).mp hy
    refine ⟨act_mem ρ he _,_,act_mem v.moves hi g,?_⟩
    rw [v.equivariant]
    exact act_mem _ hiy _
  · rintro ⟨he,j,hj,hj'⟩
    obtain ⟨z,hz,rfl⟩ := (mem_act ρ).mp he
    obtain ⟨i,hi,rfl⟩ := (mem_act _).mp hj
    rw [v.equivariant] at hj'
    obtain ⟨y,hy,h⟩ := (mem_act _).mp hj'
    obtain rfl := (ρ.actEquiv g.val).injective h
    exact ⟨_,(v.mem_portion _ _ _).mpr ⟨hz,i,hi,hy⟩,rfl⟩

def Realizes (F : Finset X) (b : ℕ) : Prop :=
  ∃ S : Finset (Fin v.arity), S.card ≤ b ∧ v.portion E S = F

abbrev localAction := (action ρ).comap v.stab.subtype

abbrev localGroup (K : Subgroup G) := K.comap v.stab.subtype

variable {K : Subgroup G} {F : Finset X} {b : ℕ} (hE : Stable ρ K E) (hF : v.Realizes E F b)

include hE hF in
theorem short_orbit :
    volume v.localAction (v.localGroup K) F ≤ (choices (List.finRange v.arity) b).length := by
  obtain ⟨S,hs,rfl⟩ := hF
  let l := (choices (List.finRange v.arity) b).map (v.portion E)
  have h : images v.localAction (v.localGroup K) (v.portion E S) ⊆ (l.toFinset : Set (Finset X)) := by
    rintro _ ⟨g,rfl⟩
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨(action v.moves).act S g.val,?_,?_⟩
    · rw [mem_choices _ List.mem_finRange,card_act]
      exact hs
    · change _ = (action ρ).act (v.portion E S) g.val.val
      rw [v.portion_act,hE g.val.val g.property]
  have h' := Nat.card_le_card_of_injective _ (Set.inclusion_injective h)
  change _ ≤ Nat.card l.toFinset at h'
  rw [Nat.card_eq_fintype_card (α := ↥l.toFinset),Fintype.card_coe] at h'
  exact h'.trans ((List.toFinset_card_le l).trans_eq (List.length_map _))

include hE hF in
theorem local_eq (g : v.stab) (hg : g ∈ v.localGroup K) (j : v.stab) (hj : j ∈ v.localGroup K)
    (he : v.moves.toPerm g = v.moves.toPerm j) :
    v.localAction.act F g = v.localAction.act F j := by
  obtain ⟨S,_,rfl⟩ := hF
  have hp : v.moves.actEquiv g = v.moves.actEquiv j := by
    have h : v.moves.toPerm g⁻¹ = v.moves.toPerm j⁻¹ := by rw [map_inv,map_inv,he]
    simpa only [RightAction.toPerm,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv] using h
  rw [localAction,RightAction.comap_act,RightAction.comap_act,Subgroup.subtype_apply,Subgroup.subtype_apply,
    v.portion_act,v.portion_act,hE g.val hg,hE j.val hj]
  exact congrArg (fun p : Equiv.Perm (Fin v.arity) => v.portion E (S.map p.toEmbedding)) hp

end Site
end GI.Selection
