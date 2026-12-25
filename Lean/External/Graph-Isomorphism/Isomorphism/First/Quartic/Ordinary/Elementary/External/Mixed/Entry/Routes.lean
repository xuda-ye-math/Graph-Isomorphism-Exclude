module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Entry.Branch
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Branches

@[expose] public section

/-!
# Splitting a cell reply tape by the exact branch lengths
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open ShortRead

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h

variable (hf : ∀ i, Span.Faithful (b i).x) (j : ∀ i, (b i).x.I)
    (u : Shown Γ (fun i => board (b i).x.a) (fun i => (b i).roll.atRow (j i)))
include hf u


theorem routes :
    Positioned (Γ.bindFin fun i => ((b i).branches (j i)).length)
      (fun z => (b z.1).route (j z.1) (((b z.1).branches (j z.1)).get z.2)) :=
  ⟨h.liftFin _,u.liftFin _,(h.branches j u).entries,fun z => hf z.1⟩

theorem collect (op : UnitRAM.Serves) (budget : Budget) :
    Archive.Records Γ Address.mail (fun i => (b i).x.a.calls (b i).i (j i)) := by
  have packets := (h.routes hf j u).outgoing op budget
  have w := Archive.join (fun i => (b i).branches (j i)) (fun i => (b i).trips (j i))
    (h.branches j u).count packets
  exact w.congr fun i => ((b i).calls (j i)).symm

theorem resolve (op : UnitRAM.Serves) (budget : Budget) (join : Joined)
    (d : Archive.Records Γ Local.Task.reply (fun i => (b i).x.a.calls (b i).i (j i))) :
    Word (Γ.bindFin fun i => ((b i).branches (j i)).length)
      (fun z => ((b z.1).route (j z.1) (((b z.1).branches (j z.1)).get z.2)).output) := by
  have ro := h.routes hf j u
  exact ro.receive op join
    (Archive.each (fun i => (b i).branches (j i)) (fun i => (b i).trips (j i))
      (ro.outgoing op budget) (d.congr fun i => (b i).calls (j i)))

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

