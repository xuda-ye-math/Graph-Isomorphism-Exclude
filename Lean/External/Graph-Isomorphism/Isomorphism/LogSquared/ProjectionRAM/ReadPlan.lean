module

public import Isomorphism.LogSquared.ProjectionRAM.Sequence

@[expose] public section

/-! # Reading the packed chief plan and accessing a single framed row -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}
open GI.RAM.First.Quartic GI.RAM.Quartic.Aligned.Common
namespace Site
variable (s : Step j)

theorem readPlan (h : One.Reads Γ q) :
    Word Γ (fun i => (q i).x.pairs (entry (q i).x.t (record s (q i)).top
      (record s (q i)).full).data) ∧
    Word Γ (fun i => frames line (record s (q i)).rows) := by
  have data : Inflation.Plan.Data Γ (fun i => (q i).x.t.J) :=
    ⟨h.given.n,h.given.generators⟩
  have w := GI.RAM.QuarticProjection.Inflation.Plan.build_word data
    (Num.const Γ 0) h.given.relations
  let a := fun i => record s (q i)
  obtain ⟨l,r⟩ := Fields.split (w := fun i => slice (a i).top)
    (tail := fun i => frames line (a i).rows) (w.congr fun i => (a i).schedule)
  exact ⟨entry_pairs h _ (fun i => (a i).full) l,r⟩

variable {l : ∀ i, List (Site (q i))}

theorem singleRow (w : Word Γ (fun i => frames line (l i)))
    (a : ∀ i, Fin (l i).length) (h : Num Γ (fun i => (a i).val)) :
    Word Γ (fun i => ((l i).get (a i)).line) := by
  choose t ht using fun i => LabelCells.frame_at line (l i) (a i)
  exact (readPair ((Restriction.skip_many w h).congr ht)).1

end Site

end GI.LogSquared.ProjectionRAM
end
