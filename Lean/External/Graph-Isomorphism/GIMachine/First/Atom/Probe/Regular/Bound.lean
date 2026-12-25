module

public import GIMachine.First.Scan.Search

@[expose] public section

/-!
# Testing the order of the subgroup on a faithful column

A successful bounded scan lists representatives of all distinct images.
On a faithful action these representatives include every element of the
generated subgroup. Conversely, all intermediate rows lie inside that
subgroup and are distinct, so a cap at least its order is sufficient.
-/

namespace GI.RAM.First.Atom.Probe.Regular

open GI.Faithful (Perm)

variable {G : Type} [Group G] {n : ℕ}

theorem stage_bound [Finite G] (ρ : RightAction G (Fin n)) (s : List G) (k : ℕ) :
    (Sift.stages (Tables.Image.action ρ) 1 s k).length ≤ Nat.card (listGroup s) := by
  classical
  let t := Sift.stages (Tables.Image.action ρ) 1 s k
  have hd : t.Nodup :=
    List.Nodup.of_map ((Tables.Image.action ρ).act 1) (Sift.stages_nodup _ _ _ _)
  have hs : (t.toFinset : Set G) ⊆ (listGroup s : Set G) :=
    fun g hg => Sift.stages_inside _ _ _ _ g (List.mem_toFinset.mp hg)
  have h := Set.ncard_mono hs
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hd] at h
  exact h.trans (Nat.card_coe_set_eq (listGroup s : Set G)).ge

theorem list_iff (ρ : RightAction G (Fin n)) (hf : Function.Injective ρ.toPerm)
    (s : List G) (cap : ℕ) :
    (Tables.Image.list ρ s cap).isSome = true ↔ Nat.card (listGroup s) ≤ cap := by
  classical
  have : Finite G := Finite.of_injective _ hf
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hb,hc⟩ := Tables.Bounded.representatives_valid ht
    have hs : (listGroup s : Set G) ⊆ (t.toFinset : Set G) := by
      intro g hg
      obtain ⟨r,hr,he⟩ := hc.complete g hg
      have e := hf ((Scan.image_eq ρ r g).mp he)
      exact List.mem_toFinset.mpr (e ▸ hr)
    have le := Set.ncard_mono hs
    rw [Set.ncard_coe_finset] at le
    exact (Nat.card_coe_set_eq (listGroup s : Set G)).le.trans
      (le.trans ((List.toFinset_card_le t).trans hb))
  · intro h
    exact Option.isSome_iff_exists.mpr
      (Tables.Bounded.representatives_complete fun k => (stage_bound ρ s k).trans h)

def columns (l : List (Perm n)) : Tables.Columns n n :=
  l.map fun p => (p,p)

theorem state_iff (f : G →* Perm n) (hf : Function.Injective f) (s : List G) (cap : ℕ) :
    (Scan.state (columns (s.map f)) cap cap).isSome = true ↔ Nat.card (listGroup s) ≤ cap := by
  let ρ := RightAction.ofPerm f
  have hf' : ρ.toPerm = f := RightAction.toPerm_ofPerm f
  have he : columns (s.map f) = s.map (f.prod ρ.toPerm) := by
    rw [columns, List.map_map, hf']
    rfl
  rw [he, Scan.state_eq, Option.isSome_map]
  exact list_iff ρ (by rw [hf']; exact hf) s cap

end GI.RAM.First.Atom.Probe.Regular
