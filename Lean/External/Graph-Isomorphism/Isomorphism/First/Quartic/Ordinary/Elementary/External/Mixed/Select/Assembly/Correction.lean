module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.Candidates

@[expose] public section

/-!
# Correcting a single conjugate label

Given a partial correction, enumerate just the orbit under the
pointwise stabilizer of the labels already fixed. The first candidate
whose corrected label occurs on the original roster is used.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Pass

variable (x : Pass) (D : x.Supply)

local instance : DecidableEq (x.Ω D) := x.decΩ D
local instance : Fintype (x.Ω D) := x.finΩ D

abbrev terms := D.toFlag.candidates x.ρ x.a.R.points x.js
abbrev accepts := D.toFlag.accepts (x.roster D)
abbrev chosen := D.toFlag.first x.ρ x.a.R.points x.js (x.roster D)
abbrev adjust := D.toFlag.adjust x.ρ x.a.R.points x.js (x.roster D)

theorem accepts_iff (a g k : x.H) :
    x.accepts D a g k ↔ ∃ b ∈ x.roster D, x.mark D (a*(k*g)) = x.mark D b := by
  simp only [accepts,Selection.Flag.accepts,List.any_eq_true,decide_eq_true_eq,mark]

end Pass

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}
    {D : ∀ i, (x i).Supply}

namespace Supplied

variable (h : Supplied Γ x D)
include h

theorem accepts (a g k : ∀ i, (x i).H)
    (ha : Scan.Table Γ (fun i => (x i).u (a i)))
    (hg : Scan.Table Γ (fun i => (x i).u (g i)))
    (hk : Scan.Table Γ (fun i => (x i).u (k i))) :
    Num Γ (fun i => bit ((x i).accepts (D i) (a i) (g i) (k i))) := by
  have ht := table_mul (fun i => (x i).u) k g h.known.scene.degree hk hg
  have hs := table_mul (fun i => (x i).u) a (fun i => k i * g i)
    h.known.scene.degree ha ht
  apply (h.catalog.contains (fun i => a i * (k i * g i)) hs
    (fun i => (x i).roster (D i)) h.roster).congr
  intro i
  exact congrArg bit (propext ((x i).accepts_iff (D i) _ _ _).symm)

theorem terms (l : ∀ i, List (x i).H) (a : ∀ i, (x i).H)
    (hl : PermList Γ (fun i => (l i).map (x i).u))
    (ha : Scan.Table Γ (fun i => (x i).u (a i))) :
    PermList Γ (fun i => ((x i).terms (D i) (l i) (a i)).map (x i).u) :=
  h.catalog.orbit a ha _ (h.fixer l hl)

theorem chosen (l : ∀ i, List (x i).H) (a g : ∀ i, (x i).H)
    (hl : PermList Γ (fun i => (l i).map (x i).u))
    (ha : Scan.Table Γ (fun i => (x i).u (a i)))
    (hg : Scan.Table Γ (fun i => (x i).u (g i))) :
    Scan.Table Γ (fun i => (x i).u ((x i).chosen (D i) (l i) (a i) (g i))) := by
  let s := fun i => (x i).terms (D i) (l i) (a i)
  let n := fun i => (s i).length
  have hs := h.terms l a hl ha
  have ht := Atom.Probe.entries (l := s) (f := fun i => (x i).u) hs h.known.scene.degree
  exact findOne (fun i => (x i).u) s (fun i => (x i).accepts (D i) (a i) (g i))
    h.known.scene.degree hs ((h.liftFin n).accepts (fun z => a z.1) (fun z => g z.1)
      (fun z => (s z.1).get z.2) (ha.liftFin n) (hg.liftFin n) ht)

end Supplied
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

