module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Entry
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Program

@[expose] public section

/-!
# Physical execution of the installed matching reduction

The abelian selector reads the adjusted packet, pads the generating
list and runs the lifted traversal on the same ordered port. The
nonabelian selector uses the labelled restriction program. Both return
a reply in the unpadded numbering of the caller.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)


variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

namespace Case

variable {c : α → Case r a}

theorem ready (aut : Family a) (v : Visible Γ (fun i => (c i).z))
    (live : Live Γ (fun i => (c i).z) (fun i => (c i).outer)) :
    Ready Γ (fun i => (c i).ground) := by
  apply initial (prepared v aut (fun i => (c i).h))
  · exact ⟨live.degree,enlarge (fun i => (c i).z.R) (fun i => (c i).z.t) live.degree
      ((Num.const Γ 16).add v.input.length) live.gens⟩
  · exact Restrict.columns_word (t := fun i => (c i).start.p.board.packet) v.adjusted

theorem port (live : Live Γ (fun i => (c i).z) (fun i => (c i).outer)) :
    Permit Γ (fun i => (c i).ground.wide) (fun i => (c i).start.worker) := by
  have route := (SessionPort.basic live).restrict
    (fun i => (c i).level.outer.used (c i).raw) (by
      intro i w hw
      change w ∈ (c i).outer.requests (c i).z.f
      rw [(c i).log]
      exact hw)
  exact (SessionPort.resize (b := fun i => (c i).level)
    (A := fun i => Answer (c i).z.carrier) (fun i => (c i).task) route).plain

end Case

theorem affine (aut : Family a) : AffineRuns r a := by
  intro α Γ z v h live
  let c := fun i => (⟨z i,h i⟩ : Case r a)
  have k := Case.ready (c := c) aut v live
  have runs := Traversal.run aut k (fun i => (c i).start) v.adjusted
    (Case.port (c := c) live)
  exact Plays.congr runs (fun i => (c i).visible.symm) (fun i => (c i).output.symm)

theorem tables (r : Rates) (aut : Family a) :
    Computes (fun d hd => Ordinary.Matching.tables r hd (aut d hd)) :=
  Primitive.tables (affine aut) Labelled.Clusters.direct aut

end GI.Quartic.TableRAM.Primitive.Abelian

