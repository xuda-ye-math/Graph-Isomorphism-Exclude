module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.SplitTrace

@[expose] public section

/-!
# Reusing the permutation and coordinate reserve

The affine stack already bounds the growth of the generator list
at every depth. Add both input row counts to its reserve. These
counts are preserved by every recursive subspace call, and the
affine residual is a local formula on a single stack command.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Formula GI.FiniteAlgebra.Dispatch.Cost
open GI.Tables

structure Reserve (X : Job) (c : Capacity X.P) (h : ℕ) : Prop where
  fit : Fits c X.N h
  rows : X.counts ≤ c.g

namespace Reserve

variable {X : Job} {c : Capacity X.P} {h k : ℕ}

theorem weaken (e : Reserve X c h) (le : k ≤ h) : Reserve X c k :=
  ⟨e.fit.weaken le,e.rows⟩

theorem lower (e : Reserve X c h) (C : X.N.Cut) (hc : C.rows.length ≤ X.N.width) :
    Reserve (X.lower C) c h :=
  ⟨e.fit.lower C hc,(X.lower_counts C).le.trans e.rows⟩

theorem second (e : Reserve X c h) (C : X.N.Cut) (v : GeneratorCoset X.N.G)
    (hv : v.generators.length ≤ Nat.card X.P * Nat.card X.P) :
    Reserve (X.second C v) c h :=
  ⟨(e.fit.upper C).restrict v.generators hv,
    ((X.upper C).restrict_counts v.generators v.rep).le.trans
      ((X.upper_counts C).le.trans e.rows)⟩

theorem expand (e : Reserve X c (h+1)) (s : List X.N.G)
    (hs : s.length ≤ X.N.gens.length + X.N.added) (w : X.N.G) :
    Reserve (X.restrict s w) c h :=
  ⟨e.fit.expand s hs,(X.restrict_counts s w).le.trans e.rows⟩

def root (Y : Job) : Capacity Y.P :=
  { Scale.root Y.toFrame with g := (Scale.root Y.toFrame).g + Y.counts }

theorem initial (Y : Job) : Reserve Y (root Y) (4*Y.N.dimension+2) := by
  have hf := Scale.fits Y.toFrame
  exact ⟨⟨hf.width,hf.points,hf.gens.trans (Nat.le_add_right _ _)⟩,Nat.le_add_left _ _⟩

theorem root_num {α : Type} {Γ : Formula.Context α} {Y : α → Job} (d : Input Γ Y) :
    Num Γ (fun i => Scale.base (Y i).p (root (Y i)).b (root (Y i)).g) := by
  have v : Num Γ (fun i => (Y i).counts) :=
    (GI.RAM.Quartic.Elimination.count d.source).add (GI.RAM.Quartic.Elimination.count d.target)
  apply ((Scale.root_num d.toData).add v).congr
  intro i
  simp only [root,Scale.base]
  omega

end Reserve

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
