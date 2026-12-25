module

public import GIReduce.Bound.Quartic.Luks.Price
public import GITheory.Group.Primitive.Quartic.Order

@[expose] public section

/-!
# A closed Luks execution for groups with bounded simple sections

The primitive image estimate is needed only through the input degree.
The group parameter and the resulting exponent occur only in the proof.
-/

namespace GI.Quartic.Luks

open GraphIso GraphIso.Cost GraphIso.Solver GraphIso.Sims

variable {d n : ℕ}

theorem primBounded_of_gammaHat {G₀ : Subgroup (Equiv.Perm (Fin n))}
    (h : GammaHat d G₀) : PrimBounded G₀ (primitiveExponent d n) :=
  primitive_order h.gamma

/-- The literal cost includes reading and generating from the full input list. -/
theorem solve_of_gammaHat {xy : StrData × StrData} {w : WinData}
    {σd : PermData} {gs : GensData} (h : GammaHat d (GensData.denote n gs))
    (hw : w.Valid n) (hσ : σd.Valid n) (hgs : GensData.AllValid n gs)
    (hinv : IsInvariant (GensData.denote n gs) (w.denote n)) :
    ∃ (ans : AnswerData Ty.unit) (tr : Trace Signature.empty),
      Runs Ctx.empty.O (luksSolver.proc Ty.denote)
        ((solveEntry Ty.unit Ty.denote (xy, w, σd, n, gs)).subst ssImpl) ans tr ∧
      tr.localCost ≤ 6640 * (n + 1) ^ (3 * primitiveExponent d n + 5) +
        60 * gs.length * (n + 1) ^ 2 ∧
      AnsOK ssDV n (w.denote n) (σd.denote n) (gs.denote n)
        (xy.1.denote n) (xy.2.denote n) ans ∧
      ∀ z : CosetData Ty.unit, ans = some z → z.2.gens.length ≤ n^2 := by
  obtain ⟨ans, tr, hr, hc, ho⟩ :=
    solve_luks (xy := xy) (primBounded_of_gammaHat h) hw hσ hgs hinv
  have hp : 1 ≤ primitiveExponent d n := Nat.succ_pos _
  exact ⟨ans, tr, hr, hc.trans (luksSimsCost_le_pow hp (WinData.length_le hw)), ho⟩

end GI.Quartic.Luks
