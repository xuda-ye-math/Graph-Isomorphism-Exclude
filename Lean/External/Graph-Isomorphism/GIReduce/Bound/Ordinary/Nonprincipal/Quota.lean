module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Nonprincipal.Select
public import GIReduce.Bound.Ordinary.Elementary.Cases
public import GIReduce.Bound.Ordinary.Elementary.Points
public import GIReduce.Bound.Ordinary.Elementary.Witness

@[expose] public section

/-!
# Supporting slots, order and height for nonprincipal orbit images

Use the computed type of each orbit sum and the first supporting
slot in the effective layer. The section map is onto the actual
affine kernel image. The terminal witness is needed only for the
stronger section and the consequent height drop.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

include hn ha in
theorem orbit_core :
    w.U.map q.leaf.frame.action.left.rangeRestrict ≤
      (q.Γ F).map q.leaf.frame.action.left.rangeRestrict := by
  rw [Γ,q.gamma_generated]
  exact (q.perfect_request F w hn ha).1

variable (O : w.Orbit (q.gamma F))

def orbitLabel : q.Label F := w.orbitType (q.gamma F) O q.leaf.simple q.leaf.positive hn

abbrev OrbitK := w.OrbitImage (q.gamma F) O

def orbitSlot : Fin F.m :=
  (q.supporters F ha (q.orbitLabel F w hn O)).min'
    (Finset.card_pos.mp (q.weight F ha (q.orbitLabel F w hn O) 1).1)

theorem orbitSlot_mem :
    q.orbitSlot F w hn ha O ∈ q.supporters F ha (q.orbitLabel F w hn O) := Finset.min'_mem _ _

include ha

theorem orbit_equiv : Nonempty (q.OrbitK F w O ≃* image (q.orbitLabel F w hn O)) :=
  w.orbitType_equiv (q.gamma F) O q.leaf.simple q.leaf.positive hn (q.orbit_core F w hn ha)

theorem orbit_order : Nat.card (q.OrbitK F w O) = Nat.card (image (q.orbitLabel F w hn O)) := by
  obtain ⟨e⟩ := q.orbit_equiv F w hn ha O
  exact Nat.card_congr e.toEquiv

theorem orbit_degree : degree (q.orbitLabel F w hn O) ≤
    Module.finrank (ZMod (B.characteristic U)) ((w.orbitSystem (q.gamma F)).Component O) :=
  w.orbitType_degree (q.gamma F) O q.leaf.simple q.leaf.positive hn (q.orbit_core F w hn ha)

theorem orbit_faithful :
    let a := q.orbitLabel F w hn O
    ∃ ρ : q.OrbitK F w O →* (simple a ≃ₗ[ZMod (B.characteristic U)] simple a),
      Function.Injective ρ ∧ GI.Linear.Irreducible ρ ∧
      ∀ g, ρ ((w.orbitGamma (q.gamma F) O).rangeRestrict g) = (model a).left g :=
  w.orbitType_faithful (q.gamma F) O q.leaf.simple q.leaf.positive hn (q.orbit_core F w hn ha)

theorem orbit_pointwise (g : q.Γ F) (i : Fin F.m)
    (hi : i ∈ q.supporters F ha (q.orbitLabel F w hn O)) (hu : U.group ≤ F.kernel)
    (h : ∀ x, F.owner x = i → q.pointAction.act x g.val = x) :
    g ∈ (w.orbitGamma (q.gamma F) O).ker := by
  rw [w.orbitType_kernel (q.gamma F) O q.leaf.simple q.leaf.positive hn (q.orbit_core F w hn ha),
    component,restrict_kernel]
  exact q.fixes_type F hu ha (q.orbitLabel F w hn O) g i hi h

theorem orbit_as_section : IsSection (image (q.orbitLabel F w hn O)) (q.OrbitK F w O) := by
  obtain ⟨e⟩ := q.orbit_equiv F w hn ha O
  exact IsSection.of_surjective e.symm.toMonoidHom e.symm.surjective

variable (hu : U.group ≤ F.kernel)

include hu in
theorem orbit_occurs :
    Occurs q.leaf.source.ambient (q.Piece F (q.orbitSlot F w hn ha O)) (q.orbitLabel F w hn O) :=
  q.occurs F ha _ hu _ (q.orbitSlot_mem F w hn ha O)

include hu in
theorem orbit_section : IsSection (q.Above F (q.orbitSlot F w hn ha O)) (q.OrbitK F w O) :=
  (q.image_section F _ _ (q.orbit_occurs F w hn ha O hu)).trans (q.orbit_as_section F w hn ha O)

include hu in
theorem orbit_quota :
    B.characteristic U ^ degree (q.orbitLabel F w hn O) * Nat.card (q.OrbitK F w O) ≤
      Nat.card (q.Below F (q.orbitSlot F w hn ha O)) := by
  rw [q.orbit_order F w hn ha O]
  exact q.image_quota F _ _ (q.orbit_occurs F w hn ha O hu)

include hu in
theorem orbit_strict :
    Nat.card (q.OrbitK F w O) < Nat.card (F.Part (q.orbitSlot F w hn ha O)) := by
  rw [q.orbit_order F w hn ha O]
  exact q.image_strict F _ _ (q.orbit_occurs F w hn ha O hu)

include hu hn in
theorem orbit_log : Nat.clog 2 (Nat.card (q.OrbitK F w O)) ≤ F.maxLog :=
  (Nat.clog_mono_right 2 (q.orbit_strict F w hn ha O hu).le).trans (F.local_le _)

variable (hl : (F.partSlice (some false)).group ≤ B.group) (ht : U.group ≤ F.leftover.group)
include hl ht

theorem orbit_witness : IsSection (F.Upper (q.orbitSlot F w hn ha O)) (q.OrbitK F w O) :=
  (q.witness_section F hl ht _ _ (q.orbit_occurs F w hn ha O (ht.trans F.leftover_inside))).trans
    (q.orbit_as_section F w hn ha O)

theorem orbit_drop (models : GI.CFSG.Factors) (estimates : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor) :
    Height.height (q.OrbitK F w O) ≤ Height.height (F.Part (q.orbitSlot F w hn ha O)) - 1 :=
  (Height.height.section_of_estimates models estimates (q.orbit_witness F w hn ha O hl ht)).trans
    (F.upper_height _)

end GI.Faithful.Ordinary.Elementary.Task
