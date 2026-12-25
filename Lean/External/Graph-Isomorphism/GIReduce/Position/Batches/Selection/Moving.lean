module

public import GIReduce.Position.Batches.Selection.Primitive

@[expose] public section

/-!
# A moved orbit

An explicit moved point gives a nontrivial transitive restriction of the
action. The same faithful permutation domain is used in the primitive
quotient construction.
-/

namespace GI.Position.Batches.Selection

variable {G X P : Type*} [Group G] [Fintype X] [DecidableEq X]
  (σ : RightAction G X) (s : List G) (hs : listGroup s = ⊤) (x : X)

def orbit := Sift.reached σ x s (Fintype.card X)

include hs in
theorem reaches (g : G) : σ.act x g ∈ orbit σ s x :=
  (Sift.mem_reached _ _ _).mpr (Sift.orbitReps_complete _ _ _
    (show g ∈ listGroup s from hs.symm ▸ Subgroup.mem_top g))

def together : RightAction G (orbit σ s x) where
  act a g := ⟨σ.act a.val g,by
    obtain ⟨r,_,he⟩ := (Sift.mem_reached _ _ _).mp a.property
    rw [← he,← σ.act_mul]
    exact reaches σ s hs x _⟩
  act_one a := Subtype.ext (σ.act_one _)
  act_mul a g h := Subtype.ext (σ.act_mul _ _ _)

theorem orbit_transitive : (together σ s hs x).Transitive := by
  intro a b
  obtain ⟨u,_,hu⟩ := (Sift.mem_reached _ _ _).mp a.property
  obtain ⟨v,_,hv⟩ := (Sift.mem_reached _ _ _).mp b.property
  refine ⟨u⁻¹*v,Subtype.ext ?_⟩
  change σ.act a.val (u⁻¹*v) = b.val
  rw [← hu,← σ.act_mul,mul_inv_cancel_left,hv]

def points := (Sift.orbitReps σ x s).map fun g =>
  (⟨σ.act x g,reaches σ s hs x g⟩ : orbit σ s x)

theorem points_full (a : orbit σ s x) : a ∈ points σ s hs x := by
  obtain ⟨r,hr,he⟩ := (Sift.mem_reached _ _ _).mp a.property
  exact List.mem_map.mpr ⟨r,hr,Subtype.ext he⟩

theorem points_length : (points σ s hs x).length ≤ Fintype.card X := by
  rw [points,List.length_map]
  exact Sift.orbitReps_length _ _ _

variable [Group.IsPerfect G] [Finite G] [Fintype P] [DecidableEq P]
  (ρ : RightAction G P) (ps : List P) (hρ : Function.Injective ρ.toPerm)
  (hp : ∀ y, y ∈ ps) {cap : ℕ} (hc : 2^(97 * Nat.card X) ≤ cap)

def moving (g : G) (hg : σ.act x g ≠ x) : Supplied G cap :=
  let a : orbit σ s x := ⟨x,by simpa only [RightAction.act_one] using reaches σ s hs x 1⟩
  let b : orbit σ s x := ⟨σ.act x g,reaches σ s hs x g⟩
  let _ : Nontrivial (orbit σ s x) := ⟨b,a,fun he => hg (congrArg Subtype.val he)⟩
  have h : Nat.card (orbit σ s x) ≤ Nat.card X :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  transitive (together σ s hs x) _ (points_full σ s hs x) s hs ρ ps hρ hp a
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)).trans hc)
    (orbit_transitive σ s hs x)

end GI.Position.Batches.Selection
