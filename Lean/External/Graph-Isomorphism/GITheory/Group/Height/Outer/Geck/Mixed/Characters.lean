module

public import GITheory.Group.Height.Outer.Geck.Mixed.Coroot
public import GITheory.Group.Height.Outer.Geck.Mixed.Separation
public import GITheory.Group.Height.Outer.Geck.Torus.Basic

@[expose] public section

/-!
# Square images and separation for split root characters

It suffices to specify a simultaneous torus action for each simple
coroot. The full family realizes every square, and on either side
of the chosen base, every two characters can be separated.
-/

namespace GI.Geck.Bruhat.RootWeights

open RootPairing

variable {ι M N I G K : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} [Group G] [Field K] {H : Subgroup G}

section Family

variable {X : I → Subgroup G} (w : RootWeights H X (fun _ => K))
  (b : P.Base) (f : I → ι)
  (h : ∀ k : b.support, ∀ t : Kˣ, ∃ a : H, ∀ i, w.χ i a = t ^ P.pairing (f i) k)

include h

theorem simple_squares : w.Squares :=
  Mixed.squares b w.χ f h

theorem simple_separated [Finite ι] [P.IsReduced] [Finite K]
    (hq : 5 < Nat.card K) (hf : Function.Injective f)
    (hn : ∀ i j, P.root (f i) ≠ -P.root (f j)) : w.Separated := by
  intro i j hij
  obtain ⟨k,l,t,s,he,hne⟩ := separation_small P b K hq (f i) (f j) (hf.ne hij) (hn i j)
  obtain ⟨a,ha⟩ := h k t
  obtain ⟨c,hc⟩ := h l s
  exact ⟨a*c,by rw [map_mul,ha,hc,he],by rw [map_mul,ha,hc]; exact hne⟩

end Family

section Sides

variable [Finite ι] [P.IsReduced] [Finite K] {X : ι → Subgroup G}
  (w : RootWeights H X (fun _ => K)) (b : P.Base)

theorem simple_sides
    (h : ∀ k : b.support, ∀ t : Kˣ, ∃ a : H, ∀ i, w.χ i a = t ^ P.pairing i k)
    (hq : 5 < Nat.card K) :
    w.Squares ∧ (w.reindex (fun i : {i // b.IsPos i} => i.val)).Separated ∧
      (w.reindex (fun i : {i // ¬b.IsPos i} => i.val)).Separated := by
  have hsep (p : ι → Prop) (hp : ∀ i j, p i → p j → P.root i ≠ -P.root j) :
      (w.reindex (fun i : {i // p i} => i.val)).Separated := by
    apply simple_separated _ b Subtype.val _ hq Subtype.val_injective
      (fun i j => hp _ _ i.property j.property)
    intro k t
    obtain ⟨a,ha⟩ := h k t
    exact ⟨a,fun i => ha i.val⟩
  refine ⟨w.simple_squares b id h,hsep b.IsPos ?_,hsep (fun i => ¬b.IsPos i) ?_⟩
  · intro i j hi hj he
    rw [P.root_eq_neg_iff.mp he] at hi
    exact (Base.IsPos.neg_iff_not b j).mp hi hj
  · intro i j hi hj he
    rw [P.root_eq_neg_iff.mp he] at hi
    exact hi ((Base.IsPos.neg_iff_not b j).mpr hj)

end Sides

end GI.Geck.Bruhat.RootWeights
