module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Atoms
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Chain

@[expose] public section

/-!
# Charging compressed slots of a computed packing

Every selected factor inherits the original bound on permutation
degree. For any subfamily the matrix sizes are charged to the square
of the frame dimension. This gives the unsquared dimension bound for
the product of the actual module dimensions.
-/

namespace GI.Vector.Affine.Frame

open GI.Vector.Source.Atoms GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}
    {B : N.Packing K a R}

theorem StepSelection.embeds {A : N.Advance K a R} {S : SlotFamily N} {b : ℕ}
    (s : StepSelection A S b) : ∀ i, EmbedsSym d (S.T i) := by
  cases s with
  | abelian u he => exact fun i => Empty.elim i
  | perfect u he hs h => exact u.w.embeds

theorem SelectionTrace.embeds {S : SlotFamily N} {b : ℕ} (s : SelectionTrace B S b) :
    ∀ i, EmbedsSym d (S.T i) := by
  induction s with
  | finish he h => exact fun i => Empty.elim i
  | prepend he hs A B s t ih =>
    rintro (i|i)
    · exact s.embeds i
    · exact ih i

namespace Selection

variable (s : Selection B)

theorem embeds (i : s.family.I) : EmbedsSym d (s.family.T i) :=
  s.trace.embeds i

theorem uncompressed (main : GI.CFSG.Factors) (i : s.family.I)
    (ha : ¬ Simple.NaturalAlternating (s.family.T i)) {L : Type} [Group L]
    (hL : IsSection (MulAut (s.family.T i)) L) :
    Nat.card L ≤ 2 ^ (100000 * (adaptive d N.dimension).r ^ 2) :=
  adaptive_uncompressed main (s.embeds i) ha N.dimension hL

variable {I : Type} [Fintype I] (e : I ↪ s.family.I)

include e in
theorem count_subfamily :
    2 ^ Fintype.card I ≤ N.dimension ^ 2 := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Fintype.card_le_of_injective e e.injective).trans s.slots)).trans (B.charge.trans ?_)
  rw [N.dimension_eq]
  exact N.action.slotDegree_le _

theorem dimensions (hs : N.action.Simple) (hn : 0 < N.dimension)
    {h : I → ℕ} (hh : ∀ i, h i ^ 2 ≤ N.action.slotDegree (s.family.U (e i))) :
    ∏ i, h i ≤ N.dimension := by
  have := N.dimension_pos_iff.mp hn
  have he := N.commutant_field hs hn
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← Finset.prod_pow,N.dimension_eq]
  refine (Finset.prod_le_prod (fun i _ => hh i)).trans ?_
  exact N.action.layer_product he (fun i => s.family.U (e i))
    (fun i => (s.family.slot (e i)).algebra) (fun i => (s.family.slot (e i)).center)
    (fun i j hij => s.commute (e i) (e j) (e.injective.ne hij)) Finset.univ

variable {H : Type} [Group H] {Ω : I → Type} [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (Ω i)] (X : ∀ i, Fin 4 → Finset (Ω i))
    (J : ∀ i, Subgroup (Equiv.Perm (Ω i))) (f : H →* Equiv.Perm I)
    (q : ∀ i, f.ker →* formal (X i) (J i))

theorem compressed (hs : N.action.Simple) (hn : 0 < N.dimension)
    {h : I → ℕ} (hh : ∀ i, h i ^ 2 ≤ N.action.slotDegree (s.family.U (e i)))
    (hl : ∀ i, (adaptive d N.dimension).d+2 < 2 ^ (letters (X i)).card)
    (hb : ∀ i j, 2 ^ (X i j).card ≤ h i ^ 32) :
    (branch X J f q).index ≤ N.dimension ^ 838 ∧
      2 ^ Fintype.card (Σ i, RetainedLetters (X i)) ≤ N.dimension ^ 128 := by
  have ht := s.dimensions e hs hn hh
  exact ⟨adaptive_branch X J f q (s.count_subfamily e) hl hb ht,total_retained X hb ht⟩

end Selection
end GI.Vector.Affine.Frame
