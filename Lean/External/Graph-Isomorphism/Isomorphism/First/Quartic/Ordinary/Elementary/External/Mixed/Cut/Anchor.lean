module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Rows

@[expose] public section

/-!
# Choosing anchors from row transporter lists
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


namespace Batch

variable (b : Batch)

abbrev accepts (j : b.x.I) (g : b.x.N.L) := decide (b.roll.action.act b.i g = j)

abbrev anchor (j : b.x.I) := anchorRow b.actual b.roll.action b.i j

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h


theorem paths : Num Γ (fun i => (b i).reach.length) :=
  Atom.Probe.count (l := fun i => (b i).reach) (f := fun i => (b i).x.act) h.reach

variable (j : ∀ i, (b i).x.I)
    (u : Shown Γ (fun i => board (b i).x.a) (fun i => (b i).roll.atRow (j i)))

include u

theorem accepts (g : ∀ i, (b i).x.N.L) (hg : Scan.Table Γ (fun i => (b i).x.act (g i))) :
    Num Γ (fun i => bit ((b i).accepts (j i) (g i) = true)) := by
  have w := Cover.moved (a := fun i => (b i).x.a) (I := fun i => (b i).I) h.shown g hg
  apply (Shown.equal w u).congr
  intro i
  exact congrArg bit (propext ((decide_eq_true_iff.trans ((b i).hit (g i) (j i))).symm))

theorem choices :
    Num (Γ.bindFin fun i => (b i).reach.length) (fun z =>
      bit ((b z.1).accepts (j z.1) ((b z.1).reach.get z.2) = true)) := by
  let n := fun i => (b i).reach.length
  have w := Atom.Probe.entries (l := fun i => (b i).reach)
    (f := fun i => (b i).x.act) h.reach h.visible.total
  exact (h.liftFin n).accepts (fun z => j z.1) (u.liftFin n)
    (fun z => (b z.1).reach.get z.2) w

theorem missing : Num Γ (fun i => bit ((b i).anchor (j i) = none)) :=
  find_none (l := fun i => (b i).reach) (q := fun i => (b i).accepts (j i))
    h.paths (h.choices j u)

theorem anchor (g : ∀ i, (b i).x.N.L) (hg : ∀ i, (b i).anchor (j i) = some (g i)) :
    Scan.Table Γ (fun i => (b i).x.act (g i)) := by
  obtain ⟨k,hk,eq⟩ := find_some (l := fun i => (b i).reach) (q := fun i => (b i).accepts (j i))
    h.paths (h.choices j u) hg
  have w := Atom.Probe.get (l := fun i => (b i).reach) (f := fun i => (b i).x.act)
    h.reach h.visible.total (i := k) hk
  exact Word.congr w fun i => by dsimp only; rw [eq i]

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

