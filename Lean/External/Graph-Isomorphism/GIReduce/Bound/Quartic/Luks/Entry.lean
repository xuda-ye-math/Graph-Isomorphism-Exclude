module

/-
Adapted from troyjlee/graph-iso-lean, commit
70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a, GraphIso/Luks/Entry.lean.
This version restricts the primitive order premise to degrees at most n.
SPDX-License-Identifier: Apache-2.0
See External/graph-iso-lean/LICENSE for the full license.
-/
public import GIReduce.Bound.Quartic.Luks.Correctness
public import GraphIso.Solver.Entry

@[expose] public section

/-!
# Localized Luks entry

Initial generation leaves the permutation group unchanged, so the
localized hypothesis applies to the generated list. The output
retains the same generator cap as the recursive specification.
-/

namespace GI.Quartic.Luks

open GraphIso GraphIso.Cost GraphIso.Programs GraphIso.Solver
open GraphIso.Luks hiding PrimBounded luks_spec

variable {D : Ty} {X : Ctx (groupSig D)} {DV : ℕ → GensData → D.denote → Prop}

/-- The unchanged public entry with an arbitrary compliant group backend. -/
theorem luksEntry_spec (hO : MeetsContractOn DV luksOps X.O)
    (hPre : ∀ op x, luksOps op → GroupPre DV op x → X.Pre op x) {n s R c : ℕ}
    {xy : StrData × StrData} {w : WinData} {σd : PermData} {gs : GensData}
    (B : LuksBounds X DV n s R (GensData.denote n gs))
    (hprim : PrimBounded (GensData.denote n gs) c) (hR : n ^ c ≤ R) (hw : w.Valid n)
    (hσ : σd.Valid n) (hgs : GensData.AllValid n gs)
    (hinv : IsInvariant (GensData.denote n gs) (w.denote n)) :
    ∃ ans : AnswerData D,
      RunsWithin X (luksBody D Ty.denote) (solveEntry D Ty.denote (xy, w, σd, n, gs)) ans
        (11 + X.B.call .generate (n, gs) (X.O.run .generate (n, gs)) +
          luksBound (luksQ n s B.Borb B.Bge B.Bke B.Bgt B.sKe B.Bcr B.Bgen) c w.1.length) ∧
      AnsOK DV n (w.denote n) (σd.denote n) (gs.denote n) (xy.1.denote n) (xy.2.denote n) ans ∧
      ∀ c' : CosetData D, ans = some c' → c'.2.gens.length ≤ s := by
  have hpreG : GroupPre DV .generate (n, gs) := hgs
  have hpost := hO .generate (n, gs) (Or.inr (Or.inl rfl)) hpreG
  have hsG := B.genOut gs hgs le_rfl
  rcases hG : X.O.run GroupOp.generate (n, gs) with ⟨n', gs', d⟩
  rw [hG] at hpost hsG
  obtain ⟨hn', hGv, hden⟩ := hpost
  change n' = n at hn'
  subst n'
  change GensData.denote n gs' = GensData.denote n gs at hden
  have hv : InstData.Valid (D := D) (xy, w, σd, n, gs', d) DV :=
    ⟨hw, hσ, hGv, by change IsInvariant (GensData.denote n gs') _; rw [hden]; exact hinv⟩
  obtain ⟨ans, hr, hok, hg⟩ := luks_spec hO hPre B hprim hR _ xy w σd gs' d hv hsG
    (by rw [hden]) rfl
  refine ⟨ans, ?_, ?_, hg⟩
  · apply RunsWithin.mono
    case h =>
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.call (X := X) (op := GroupOp.generate) (x := (n, gs))
        (hPre _ _ (Or.inr (Or.inl rfl)) hpreG))
      rw [hG]
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      exact RunsWithin.recur hr
    case hc =>
      simp only [Prim.cost, hG]
      omega
  · change AnsOK DV n (w.denote n) (σd.denote n) (GensData.denote n gs') _ _ ans at hok
    rw [hden] at hok
    exact hok

end GI.Quartic.Luks
