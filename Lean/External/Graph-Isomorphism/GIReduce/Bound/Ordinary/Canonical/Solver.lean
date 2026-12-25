module

public import GIReduce.Bound.Ordinary.Canonical.Frame

@[expose] public section

/-!
# Normalization before the first ordinary test

Correctness and price need only be established on tabulated frames.
Use the normalization at entry to an exact solver, before any survey
or comparison uses a lift. No invariance of the resulting query
trace under changing representatives is required.
-/

namespace GI.Faithful.Ordinary.Exact.Solver

open GI.Bound

variable {c : Rules} {d : ℕ} (A : Solver c d)

def OnTables : Prop :=
  ∀ (j : Internal d) (F : Frame j), F.Tabulated →
    ∀ (he : F.Exact) (f : ∀ z : F.Request c, z.val.Reply),
      (∀ z ∈ (A.expand j F he).requests f, z.val.Good (f z)) →
        j.Good ((A.expand j F he).run f)

def TablesPriced : Prop :=
  ∀ (j : Internal d) (F : Frame j), F.Tabulated →
    ∀ (he : F.Exact) (f : ∀ z : F.Request c, z.val.Reply),
      Query.Within (fun z => z.val.measure) f (A.expand j F he)
        (c.prices.limits (Scales.mk d) j.measure)

def normalized : Solver c d where
  expand j F he := Query.reindex (F.register.rename c)
    (A.expand j F.normalized (F.normalized_exact.mpr he))

theorem normalized_correct_of_tables (h : A.OnTables) : A.normalized.Correct := by
  intro j F he f hf
  let t := A.expand j F.normalized (F.normalized_exact.mpr he)
  have hr := Query.reindex_requests (F.register.rename c) f t
  have hu := Query.reindex_run (F.register.rename c) f t
  exact hu.symm ▸ h j F.normalized F.normalized_tabulated _ (fun z => f (F.register.rename c z))
    (fun z hz => hf (F.register.rename c z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem normalized_priced_of_tables (h : A.TablesPriced) : A.normalized.Priced := by
  intro j F he f
  exact Query.reindex_within (F.register.rename c) f (bits := fun z => z.val.measure)
    (h j F.normalized F.normalized_tabulated (F.normalized_exact.mpr he)
      (fun z => f (F.register.rename c z)))

theorem normalized_correct (h : A.Correct) : A.normalized.Correct :=
  A.normalized_correct_of_tables fun j F _ => h j F

theorem normalized_priced (h : A.Priced) : A.normalized.Priced :=
  A.normalized_priced_of_tables fun j F _ => h j F

end GI.Faithful.Ordinary.Exact.Solver
