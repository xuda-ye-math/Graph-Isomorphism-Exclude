module

public import GITheory.LogSquared.Models.PolarResult
public import GITheory.LogSquared.Models.MatrixResult
public import GITheory.LogSquared.Models.SLResult
public import GITheory.LogSquared.Models.CoverFacts

@[expose] public section

/-!
# The common cross-characteristic conclusion on the original group
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge

/-- This property quantifies over representations *after* recognition.
The list of generators is for the given acting group, not for a new group
that has to be supplied by the caller. -/
def CrossLines (T : Type) [Group T] (p : ℕ) : Prop :=
  ∀ (E K X : Type) [Field E] [DecidableEq E] [Field K] [Algebra E K] [IsAlgClosed K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} (hJ : GI.Simple.inner T ≤ J) (Q : ProjectiveRight E J X),
    (p : K) ≠ 0 → Absolute K Q (innerAction hJ) → 2 ≤ finrank E X →
    ∀ {v : List X}, Spans E v → ∀ {forms : List (Dual E X)}, Spans E forms →
    ∀ {s : List J}, listGroup s = ⊤ → HasLines Q

variable {p n : ℕ} [Fact p.Prime] [Fintype F] [DecidableEq F] [CharP F p]

theorem linear_cross (c : CoverFacts) (hn : 20 ≤ n)
    (e : Central SL(n,F) ≃* T) (w : CoverTable SL(n,F)) : CrossLines T p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  intro E K X _ _ _ _ _ _ _ _ J hJ Q hp hi hd v hv forms hf s hg
  let _ := ZMod.algebra F p
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero (α := F))
  let i : Unit ⊕ Ix m ≃ Fin (m+2) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_unit,ix_card,Fintype.card_fin]
                              omega)
  have hs : CentralSections.{0} SL(m+2,F) := c.sl (F := F) (n := m) (by omega)
  obtain ⟨t,_,ht⟩ := sl_readout (by omega) hp e hJ hi hd (hs.projective _ _) w hl i hv hf hg
  exact ⟨t,ht⟩

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem orthogonal_cross (main : GI.CFSG) (A : Matrix (Fin n) (Fin n) F)
    (hn : 20 ≤ n) (hr : (quadratic A).polarBilin.Nondegenerate)
    (e : Central (matrixOmega (value A)) ≃* T) (w : CoverTable F) : CrossLines T p := by
  intro E K X _ _ _ _ _ _ _ _ J hJ Q hp hi hd v hv forms hf s hg
  exact polar_output main hp A hn hr e hJ hi hd w hv hf hg

end GI.LogSquared.Models

