module

public import Isomorphism.First.Alternative.Labels.Pass

@[expose] public section

/-!
# Closing a table and recovering the initial orbit partition

The number of rounds is exactly the number of ordered pairs.
Starting with the edges of the generator graph gives the orbit
relation, by induction on words in the generators and their inverses.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

open Formula

def close {d : ℕ} (x : Faithful.Input d) :=
  GI.Blocks.close x.domain.ρ x.domain.points x.cover.generators

variable {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ a, Faithful.Input (d a)}
    {R : ∀ a, Relation (x a).degree}

theorem close_grid (h : Source Γ x) (hr : Grid Γ (fun a => related (R a))) :
    Grid Γ (fun a => related (close (x a) (R a))) := by
  let rel := fun a k => GI.Blocks.rounds (pass (x a)) (R a) k
  let v := fun a k => table (related (rel a k))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have state : Grid Δ (fun z => related (rel z.1 z.2)) := Word.input Δ none
  have step := pass_grid (h.weaken inc) (R := fun z : α × ℕ => rel z.1 z.2) state
  have cap := h.degree.mul (h.degree.mul (Num.const _ 2))
  have done := Word.iterate (v := v) hr.word (h.degree.mul h.degree) step.word cap
    (fun a k _ => table_length _)
  apply done.congr
  intro a
  simp only [close,GI.Blocks.close,Fintype.card_prod,Fintype.card_fin]
  rfl

def edges {d : ℕ} (x : Faithful.Input d) : Relation x.degree :=
  Finset.univ.filter fun p => ∃ g ∈ Sift.letters x.cover.generators,
    x.domain.ρ.act p.1 g = p.2

theorem edge_iff {d : ℕ} (x : Faithful.Input d) (i j : Fin x.degree) :
    (i,j) ∈ edges x ↔ ∃ g ∈ Sift.letters x.cover.generators, x.domain.ρ.act i g = j := by
  rw [edges,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

theorem edges_grid (h : Source Γ x) : Grid Γ (fun a => related (edges (x a))) := by
  apply Grid.build h.degree
  intro β Δ e inc i j hi hj
  have ht := (h.weaken inc).letter hi hj (fun b u _ => u = j b)
    (fun _ f _ _ hu _ => Check.finEq hu (hj.weaken f))
  exact ht.congr fun _ => (edge_iff _ _ _).symm

theorem orbit_eq {d : ℕ} (x : Faithful.Input d) (i j : Fin x.degree) :
    (i,j) ∈ close x (edges x) ↔ x.domain.ρ.orbitPartition ⊤ i j := by
  let D := x.domain
  let s := x.cover.generators
  constructor
  · have he : GI.Blocks.Refines (edges x) (D.ρ.orbitPartition ⊤) := by
      rintro ⟨u,v⟩ hp
      obtain ⟨g,_,hg⟩ := (edge_iff x u v).mp hp
      exact ⟨g,Subgroup.mem_top _,hg⟩
    exact fun h => GI.Blocks.close_refines D.ρ D.points s (D.ρ.orbit_invariant ⊤) he
      (p := (i,j)) h
  rintro ⟨g,_,rfl⟩
  let r := GI.Blocks.asSetoid D.ρ D.points s D.covers
    (GI.Blocks.close_fixed D.ρ D.points s (edges x))
  have hg : g ∈ listGroup s := x.cover.generated.symm ▸ Subgroup.mem_top _
  change r i (D.ρ.act i g)
  apply Sift.word_induction hg
  · rw [D.ρ.act_one]
  intro u _ a ha hu
  rw [D.ρ.act_mul]
  apply r.trans hu
  exact GI.Blocks.close_contains D.ρ D.points s (edges x)
    ((edge_iff x _ _).mpr ⟨a,ha,rfl⟩)

theorem initial_grid (h : Source Γ x) :
    Grid Γ (fun a => ((x a).domain.forest (x a).cover.generators (x a).cover.generated 0).r.r) := by
  apply (close_grid h (R := fun a => edges (x a)) (edges_grid h)).congr
  intro a i j
  rw [GI.Service.Domain.forest_zero]
  exact orbit_eq _ _ _

end GI.RAM.FrameTable.Labels
