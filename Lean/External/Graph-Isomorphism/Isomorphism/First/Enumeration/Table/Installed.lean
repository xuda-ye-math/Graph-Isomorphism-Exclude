module

public import Isomorphism.First.Enumeration.Table.Traversal

@[expose] public section

/-!
# The ordinary numbered table reduction at the enumeration bound

The same service family supplies both the direct and split ports.
The exceptional automorphism estimate only enters its correctness
proof. The affine and labelled executions use the computed input data.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {α : Type} {Γ : Context α}

variable {r : Rates} {a : ℕ} {z : α → Ground r a}

theorem enumInitial (h : EnumerationGiven Γ (fun i => (z i).y)) (ambient : Base Γ (fun i => (z i).x))
    (cols : Scan.Batch Γ (fun i => (z i).base.gens.map ((z i).base.action.prod
      ((z i).y.x.P.subtype.comp (z i).D.project)))) : EnumerationReady Γ z := by
  refine ⟨h,⟨ambient.degree,?_,ambient.start⟩,?_⟩
  · apply Word.congr (First.Direct.Extension.left ambient.degree h.data.size cols)
    intro i
    apply congrArg (Codec.permutation _).list.put
    exact List.map_map
  · apply Word.congr (First.Direct.Extension.right ambient.degree h.data.size cols)
    intro i
    apply congrArg (Codec.permutation _).list.put
    dsimp only
    rw [List.map_map,Ground.raw,List.map_map]
    rfl

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

namespace Case

variable {c : α → Case r a}

theorem enumReady (aut : Family a) (v : EnumerationVisible Γ (fun i => (c i).z))
    (live : Live Γ (fun i => (c i).z) (fun i => (c i).outer)) :
    EnumerationReady Γ (fun i => (c i).ground) := by
  apply enumInitial (preparedEnumeration v aut (fun i => (c i).h))
  · exact ⟨live.degree,enlarge (fun i => (c i).z.R) (fun i => (c i).z.t) live.degree
      ((Num.const Γ 16).add v.input.length) live.gens⟩
  · exact Restrict.columns_word (t := fun i => (c i).start.p.board.packet) v.adjusted

end Case

theorem enumerationAffine (aut : Family a) : EnumerationAffineRuns r a := by
  intro α Γ z v h live
  let c := fun i => (⟨z i,h i⟩ : Case r a)
  have k := Case.enumReady (c := c) aut v live
  have runs := Traversal.enumerationRun aut k (fun i => (c i).start) v.adjusted
    (Case.port (c := c) live)
  exact Plays.congr runs (fun i => (c i).visible.symm) (fun i => (c i).output.symm)

theorem enumerationTables (r : Rates) (aut : Family a) :
    EnumerationComputes (fun d hd => Ordinary.Matching.tables r hd (aut d hd)) :=
  Primitive.enumerationTables (enumerationAffine aut) Labelled.Interpreter.enumerationDirect aut

end GI.Quartic.TableRAM.Primitive.Abelian
