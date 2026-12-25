module

public import GIReduce.Vector.Affine.Principal.Packing
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Family

@[expose] public section

/-!
# Tracing the selection made at one centralizer step

All perfect factors enter the family, independently of the threshold for
retaining alternating letters. An abelian step consumes one algebra slot
and supplies no nonabelian factor.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode} {a R : ℕ}

theorem PerfectLayer.advance_info [DecidableEq P] [Nontrivial N.V]
    (u : N.PerfectLayer K) (he : IsField (N.action.intertwiners ⊤))
    (hs : N.action.Simple) (h : Simple.ExceptionalAut.{0} d a) :
    let A : N.Advance K a R := u.advance he hs h
    A.layer = u.w.upper ∧ A.slots = u.w.points.length ∧ A.kept ≤ u.w.points.length := by
  unfold PerfectLayer.advance
  dsimp only
  split
  · exact ⟨rfl,rfl,Nat.zero_le _⟩
  · split
    · exact ⟨rfl,rfl,le_rfl⟩
    · exact ⟨rfl,rfl,Nat.zero_le _⟩

/-- The execution records exactly which family each genuine step contributes. -/
inductive StepSelection : N.Advance K a R → SlotFamily N → ℕ → Prop
  | abelian [Nontrivial N.V] (u : N.AbelianLayer K) (he : IsField (N.action.intertwiners ⊤)) :
      StepSelection (u.advance he) (SlotFamily.empty N) 1
  | perfect [DecidableEq P] [Nontrivial N.V] (u : N.PerfectLayer K)
      (he : IsField (N.action.intertwiners ⊤)) (hs : N.action.Simple)
      (h : Simple.ExceptionalAut.{0} d a) :
      StepSelection (u.advance he hs h) (u.family he hs) 0

theorem StepSelection.summary {A : N.Advance K a R} {S : SlotFamily N} {b : ℕ}
    (s : StepSelection A S b) :
    S.Commutes ∧ (∀ i, S.U i ≤ A.layer.group) ∧
      A.kept ≤ Fintype.card S.I ∧ Fintype.card S.I + b = A.slots := by
  cases s with
  | abelian u he =>
    refine ⟨fun i => Empty.elim i,fun i => Empty.elim i,Nat.zero_le _,?_⟩
    change Fintype.card Empty + 1 = 1
    rw [Fintype.card_empty]
  | perfect u he hs h =>
    obtain ⟨hl,hc,hk⟩ := u.advance_info (R := R) he hs h
    refine ⟨u.family_commutes he hs,?_,?_,?_⟩
    · rw [hl]
      exact u.w.upper_le
    · exact hk.trans u.rows.symm.le
    · rw [Nat.add_zero,hc]
      exact u.rows

end GI.Vector.Affine.Frame
