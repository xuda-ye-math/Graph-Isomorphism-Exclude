module

/-
Adapted from troyjlee/graph-iso-lean, commit
70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a, GraphIso/Solver/Luks.lean.
The localized entry preserves the generator cap after backend substitution.
SPDX-License-Identifier: Apache-2.0
See External/graph-iso-lean/LICENSE for the full license.
-/
public import GIReduce.Bound.Quartic.Luks.Entry
public import GraphIso.Solver.Luks

@[expose] public section

/-!
# Luks's strategy with the Schreier–Sims backend

The solver and its entry are fixed. The exponent `c` is used only
to bound the number of block kernel cosets and the resulting cost.
-/

namespace GI.Quartic.Luks

open GraphIso GraphIso.Cost GraphIso.Solver
open GraphIso.Sims hiding solve_luks
open GraphIso.Luks hiding PrimBounded luksEntry_spec

variable {n c : ℕ} {xy : StrData × StrData} {w : WinData} {σd : PermData} {gs : GensData}

/-- The charged run includes initial generation on the full input list. -/
theorem sims_entry (hprim : PrimBounded (GensData.denote n gs) c)
    (hw : w.Valid n) (hσ : σd.Valid n) (hgs : GensData.AllValid n gs)
    (hinv : IsInvariant (GensData.denote n gs) (w.denote n)) :
    ∃ ans : AnswerData Ty.unit,
      RunsWithin ssCtx (luksBody Ty.unit Ty.denote)
        (solveEntry Ty.unit Ty.denote (xy, w, σd, n, gs)) ans
        (luksSimsCost n gs.length w.1.length c) ∧
      AnsOK ssDV n (w.denote n) (σd.denote n) (gs.denote n)
        (xy.1.denote n) (xy.2.denote n) ans ∧
      ∀ z : CosetData Ty.unit, ans = some z → z.2.gens.length ≤ n^2 := by
  rw [sq]
  exact luksEntry_spec (X := ssCtx) (DV := ssDV) (xy := xy)
    (fun op x _ hx => ssOracle_meets op x hx) (fun _ _ _ hx => hx)
    (ssLuksBounds n (n ^ c) _) hprim le_rfl hw hσ hgs hinv

/-- The polynomial estimate holds on every valid invariant window. -/
theorem sims_entry_price (hprim : PrimBounded (GensData.denote n gs) c) (hc : 1 ≤ c)
    (hw : w.Valid n) (hσ : σd.Valid n) (hgs : GensData.AllValid n gs)
    (hinv : IsInvariant (GensData.denote n gs) (w.denote n)) :
    ∃ ans : AnswerData Ty.unit,
      RunsWithin ssCtx (luksBody Ty.unit Ty.denote)
        (solveEntry Ty.unit Ty.denote (xy, w, σd, n, gs)) ans
        (6640 * (n + 1) ^ (3 * c + 5) + 60 * gs.length * (n + 1) ^ 2) ∧
      AnsOK ssDV n (w.denote n) (σd.denote n) (gs.denote n)
        (xy.1.denote n) (xy.2.denote n) ans ∧
      ∀ z : CosetData Ty.unit, ans = some z → z.2.gens.length ≤ n^2 := by
  obtain ⟨ans, hr, hok, hg⟩ := sims_entry (xy := xy) hprim hw hσ hgs hinv
  exact ⟨ans, hr.mono (luksSimsCost_le_pow hc (WinData.length_le hw)), hok, hg⟩

/-- Substituting the backend yields the same answer in a closed execution. -/
theorem solve_luks (hprim : PrimBounded (GensData.denote n gs) c)
    (hw : w.Valid n) (hσ : σd.Valid n) (hgs : GensData.AllValid n gs)
    (hinv : IsInvariant (GensData.denote n gs) (w.denote n)) :
    ∃ (ans : AnswerData Ty.unit) (tr : Trace Signature.empty),
      Runs Ctx.empty.O (luksSolver.proc Ty.denote)
        ((solveEntry Ty.unit Ty.denote (xy, w, σd, n, gs)).subst ssImpl) ans tr ∧
      tr.localCost ≤ luksSimsCost n gs.length w.1.length c ∧
      AnsOK ssDV n (w.denote n) (σd.denote n) (gs.denote n)
        (xy.1.denote n) (xy.2.denote n) ans ∧
      ∀ z : CosetData Ty.unit, ans = some z → z.2.gens.length ≤ n^2 := by
  obtain ⟨ans, ⟨tr, hr, hc, hpre⟩, hok, hg⟩ := sims_entry (xy := xy) hprim hw hσ hgs hinv
  obtain ⟨tr', hr', hc'⟩ := Runs.subst ssImpl_implements hr hpre
  rw [Trace.cost_empty] at hc'
  exact ⟨ans, tr', hr', hc'.trans hc, hok, hg⟩

end GI.Quartic.Luks
