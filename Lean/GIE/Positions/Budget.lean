module

public import GIE.Positions.Combine
public import GIE.Positions.Packing

@[expose] public section

/-! # The accumulated index over elementary and simple slots -/

noncomputable section
namespace GIE.Positions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical
variable (x : Root)
open scoped Root

open GI.LogSquared.Alphabet
variable {r : ℕ}

theorem dimensions (h : x.N.dimension ≤ 2^r) :
    (∏ a, x.width a) ≤ 2^r ∧ (∏ j, x.otherWidth j) ≤ 2^r := by
  have hd := x.dimensions
  have hc := hd.2.2.1.trans h
  rw [← hd.2.1] at hc
  have hu := Nat.pos_of_ne_zero (show x.rank ≠ 0 from by
    intro e
    have f := hd.2.1
    rw [e,zero_mul] at f
    exact x.last.positive.ne f)
  have le := (Nat.le_mul_of_pos_left x.delta hu).trans hc
  refine ⟨hd.2.2.2.trans le,?_⟩
  rw [← x.exactProduct] at le
  exact (Nat.le_mul_of_pos_left _ (Finset.prod_pos fun i _ =>
    (by decide : 0 < 2).trans_le (x.verified i).positive)).trans le

theorem parts (main : GI.CFSG) (hd : x.d ≤ 2^r) (h : x.N.dimension ≤ 2^r)
    (p : ∏ i, degree x i ≤ 2^r) :
    ∃ H : Subgroup x.last.child.G, H.index ≤ (2^r)^(32*r+1+9*r*Elements.cost+r) ∧
      ∀ g ∈ H, ∀ i, Restricts x (.inl i) g := by
  have hw := (dimensions x h).1
  have hj := population (fun i => (x.verified i).positive) hw
  have hb := budget_product hj hw p (32*r+1) (9*r*Elements.cost)
  suffices key : ∀ i, ∃ H : Subgroup x.last.child.G,
      H.index ≤ linePrice x r i * Nat.card x.chief.activeSlots ∧
        ∀ g ∈ H, Restricts x (.inl i) g by
    obtain ⟨H,a,e⟩ := intersection _ _ key
    exact ⟨H,a.trans hb,e⟩
  intro i
  obtain ⟨H,a,e⟩ := local_group x main i hd
    (each (fun j => (by decide : 0 < 2).trans_le (two x j)) p i)
  refine ⟨H.map (x.chief.slotFix i).subtype,?_,?_⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul a (fix_index x.chief.activePerm i)
  · rintro _ ⟨g,hg,rfl⟩
    exact turn x i g (e g hg)

theorem rest (h : x.N.dimension ≤ 2^r) :
    ∃ H : Subgroup x.last.child.G, H.index ≤ (2^r)^(4*r+2) ∧
      ∀ g ∈ H, ∀ i, Restricts x (.inr i) g := by
  have hw := (dimensions x h).2
  have hp (j : x.chief.otherSlots) : 0 < x.otherWidth j :=
    Nat.pos_of_ne_zero (x.chief.native_nonzero j.val)
  have key (j) : ∃ H : Subgroup x.last.child.G,
      H.index ≤ x.otherWidth j^(4*r+2) ∧ ∀ g ∈ H, Restricts x (.inr j) g := by
    obtain ⟨H,a,e⟩ := elementary x j
    exact ⟨H,a.trans (elementary_bound (hp j) (each hp hw j)),fun g hg => still x j g (e g hg)⟩
  obtain ⟨H,a,e⟩ := intersection _ _ key
  rw [Finset.prod_pow] at a
  exact ⟨H,a.trans (Nat.pow_le_pow_left hw _),e⟩

end GIE.Positions
