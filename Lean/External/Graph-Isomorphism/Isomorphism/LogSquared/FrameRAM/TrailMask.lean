module

public import Isomorphism.LogSquared.FrameRAM.Trail

@[expose] public section

/-! # Associativity of deletion in root coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Trail
variable {r a b : Node} (j : Trail r a) (k : Trail a b)

theorem across {U V W : Type} (f : V ↪ W) (h : U ↪ V) (y : V) :
    f y ∈ Set.range (h.trans f) ↔ y ∈ Set.range h := by
  constructor
  · rintro ⟨z,e⟩
    exact ⟨z,f.injective e⟩
  rintro ⟨z,rfl⟩
  exact ⟨z,rfl⟩

theorem mem_image {U V : Type} [DecidableEq V] (f : U ↪ V) (B : Finset U) (x : U) :
    f x ∈ B.image f ↔ x ∈ B := by
  simp [Finset.mem_image,f.injective.eq_iff]

theorem deleted_trans :
    deleted (a := b) (r := r) (k.site.trans j.site) =
      j.omitSet ∪ k.omitSet.image j.site := by
  ext y
  rw [Finset.mem_union,deleted_iff,deleted_iff]
  by_cases h : y ∈ Set.range j.site
  · obtain ⟨x,rfl⟩ := h
    rw [across,mem_image,deleted_iff]
    exact (or_iff_right (not_not.mpr ⟨x,rfl⟩)).symm
  have t : y ∉ Set.range (k.site.trans j.site) := by
    rintro ⟨x,rfl⟩
    exact h ⟨k.site x,rfl⟩
  exact iff_of_true t (Or.inl h)

theorem combine (C B : Finset r.v.P.I) (g : r.Universe) :
    Model.clip (v := r) C (Model.clip (v := r) B g) = Model.clip (v := r) (B ∪ C) g := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases h : i ∈ C <;> simp [Model.clip,h]

theorem range_trans {U V W U' V' W' : Type} (s : V ↪ W) (t : U ↪ V)
    (f : V' ↪ W') (g : U' ↪ V') (y : W') (o : W' → W) (p : V' → V)
    (a : ∀ x, o (f x) = s (p x)) (h : y ∈ Set.range f ↔ o y ∈ Set.range s)
    (e : ∀ x, x ∈ Set.range g ↔ p x ∈ Set.range t) :
    y ∈ Set.range (g.trans f) ↔ o y ∈ Set.range (t.trans s) := by
  by_cases z : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := z
    rw [across,a,across,e]
  constructor
  · rintro ⟨x,rfl⟩
    exact (z ⟨g x,rfl⟩).elim
  rintro ⟨x,hx⟩
  exact (z (h.mpr ⟨t x,hx⟩)).elim
end Trail

end Node

end GI.LogSquared.FrameRAM
end
