module

public import GITheory.LogSquared.Models.Readout
public import GITheory.Bound.Intersection.Enumeration

@[expose] public section

/-!
# Propagating generator pairs by product-group closure
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.Faithful.Enumeration

variable {U : Type} [Group U] [DecidableEq T] [DecidableEq U]

def trials (u : List T) (v : List U) : List (List (T × U)) :=
  (candidates u).flatMap fun a =>
    (candidates v).map fun b => words (a.zip b) (u.length*v.length)

theorem trials_size (u : List T) (v : List U) :
    (trials u v).length ≤ volume u.length * volume v.length := by
  refine (batch_size _ _ (n := volume v.length) ?_).trans
    (Nat.mul_le_mul_right _ (candidates_size _))
  intro a _
  rw [List.length_map]
  exact candidates_size _

theorem graph_closure [Finite T] [Finite U] {a : List T}
    (ha : listGroup a = ⊤) (e : T ≃* U) {n : ℕ} (hn : Nat.card (T × U) ≤ n)
    (x : T) (y : U) : (x,y) ∈ words (a.zip (a.map e)) n ↔ e x = y := by
  let f := (MonoidHom.id T).prod e.toMonoidHom
  have he : a.zip (a.map e) = a.map f := by
    have h := List.zip_map' (l := a) (f := id) (g := e)
    rw [List.map_id] at h
    exact h
  rw [complete hn,he,listGroup_map,ha,Subgroup.map_top]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (z,e z) = (x,y) from hz)
    rfl
  · rintro rfl
    exact ⟨x,rfl⟩

theorem trials_complete [Finite T] [Finite U] (h : Seeded T) (e : T ≃* U)
    {u : List T} {v : List U} (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T)
    (hv : ∀ x, x ∈ v) (hvn : v.length = Nat.card U) :
    ∃ R ∈ trials u v, test u v R = true ∧ read R = ⇑e := by
  obtain ⟨a,h₁,hg,h₂⟩ := paired_candidates h e hu hun hv hvn
  refine ⟨_,List.mem_flatMap.mpr ⟨a,h₁,List.mem_map.mpr ⟨a.map e,h₂,rfl⟩⟩,?_⟩
  exact test_graph hu hv _ e (graph_closure hg e (by rw [Nat.card_prod,hun,hvn]))

end GI.LogSquared.Models

