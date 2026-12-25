module

public import GIReduce.Vector.Weights.Enumeration.Frame

@[expose] public section

/-!
# Recovering a weighted selection from the original anchors

An ordinary child keeps its parent's permutation domain. Its anchor at
a retained position is exactly the old anchor. Consequently one fixed
rule can recover the seed of every weighted state from the current
positions alone. No subgroup of the original hierarchy is stored in
a recursive packet.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector.Enumeration

open GI.Selection GI.Primitive

structure Guide (ι P : Type) (t : ℕ) where
  W : Plan ι t
  [finiteZ : Fintype W.Z]
  size : Fintype.card W.Z = W.D
  anchor : W.Z ↪ P
  width : W.Z → ℕ

attribute [instance] Guide.finiteZ

namespace Guide

variable {G P ι F : Type} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
    (A : Guide ι P t) (N : Node.{0} G ι P F t)

def weight := omegaSum A.width

def clock := 2^(State.factor * (A.weight + A.W.s.d) + frameLog A.W.D A.W.s t)

def room := 2^frameLog A.W.D A.W.s t

def Matches (T : Track A.W.ρ N.positions) :=
  (∀ y, A.anchor (T.keep y) = N.R.domain.anchor y) ∧
    ∀ y, A.width (T.keep y) = N.width A.W.e y

structure Good : Prop where
  size : N.degree ≤ A.W.D
  widths : N.Widths A.W.e
  tracked : ∃ T : Track A.W.ρ N.positions, A.Matches N T

variable [DecidableEq P]

def marked (I : Finset N.X) : Finset A.W.Z :=
  Finset.univ.filter fun z => A.anchor z ∈ I.image N.R.domain.anchor

abbrev level := N.focus A.W.e
abbrev active := same (N.width A.W.e) (A.level N)
abbrev goal := target A.W.s.d (A.level N)

def picked := A.W.A.choose (A.marked N (A.active N)) (A.goal N)

def seed :=
  if A.goal N ≤ (A.active N).card then
    (A.active N).filter fun y => N.R.domain.anchor y ∈ (A.picked N).image A.anchor
  else A.active N

def rule : CoverRule.{0} G ι P F t := fun N => N.surround (A.seed N)

variable (z : State.{0} G P F A.W) (h : A.Matches z.N z.T)

include h

theorem marked_eq (I : Finset z.N.X) : A.marked z.N I = I.map z.T.keep := by
  ext x
  simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_map]
  exact exists_congr fun y => and_congr_right fun _ => by rw [← h.1,A.anchor.injective.eq_iff]

theorem seed_eq : A.seed z.N = z.seed := by
  unfold seed
  have hm := A.marked_eq z h z.active
  change A.marked z.N (A.active z.N) = _ at hm
  rw [picked,hm]
  unfold State.seed Track.seed
  split
  · apply Finset.filter_congr
    intro y _
    rw [← h.1]
    simp only [Finset.mem_image,A.anchor.injective.eq_iff,exists_eq_right]
  · rfl

theorem rule_eq : A.rule z.N = z.roster := by
  rw [rule,A.seed_eq z h]
  rfl

omit [DecidableEq P] in
theorem weight_le : omegaSum (z.N.width A.W.e) ≤ A.weight := by
  exact Finset.sum_le_sum_of_injOn z.T.keep z.T.keep.injective.injOn (Finset.subset_univ _)
    (fun y _ => (congrArg height (h.2 y)).ge) (fun _ _ _ => Nat.zero_le _)

variable [Fintype P] [DecidableEq G] [DecidableEq F] [Finite G]

theorem child_matches (p : z.N.Rows) (i : p.Index) (q : z.N.Vector p i)
    (v : z.N.Valid p i q) (a : z.N.Coefficients p i q) :
    A.Matches (z.N.child p i q v a) (z.N.below z.T p i q v a) :=
  ⟨fun x => h.1 x.val,fun x => h.2 x.val⟩

omit h in
theorem Good.child {A : Guide ι P t} {N : Node.{0} G ι P F t} (g : A.Good N)
    (C : N.Cover) (i : C.p.Index) (q : N.Vector C.p i) (v : N.Valid C.p i q)
    (a : N.Coefficients C.p i q) : A.Good (N.child C.p i q v a) := by
  obtain ⟨T,hT⟩ := g.tracked
  exact ⟨(N.decreases C i).le.trans g.size,N.widths_child _ g.widths _ _ _ _ _,
    N.below T _ _ _ _ _,A.child_matches ⟨N,T,g.size,g.widths⟩ hT _ _ _ _ _⟩

end Guide
end GI.Position.Batches.Mixed.Vector.Enumeration
