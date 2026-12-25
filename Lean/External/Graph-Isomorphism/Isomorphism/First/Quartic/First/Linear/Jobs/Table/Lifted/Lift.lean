module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Factors
public import GIMachine.First.Quartic.LowerOps.Grid

@[expose] public section

/-!
# Exposing the two endpoints in the ambient numbering

The preimage lists are computed with the original kernel and lift
operations. In particular the choice of representatives is not
substituted by an arbitrary list with the same generated group.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic (LowerOps.Data)

variable {α : Type} {Γ : Context α}

theorem Ready.projection {z : α → Ground} (h : Ready Γ z) :
    Scan.Batch Γ (fun i => (z i).D.base.gens.map (First.Factor.visible (z i).D)) := by
  let s := fun i => (z i).base.gens
  let g := fun i t => ((z i).D.project t).val
  have hp : PermList Γ (fun i => (s i).map (g i)) := by
    apply Word.congr h.raw
    intro i
    exact congrArg (Codec.permutation _).list.put List.map_map
  apply Word.congr (First.Direct.Extension.paired s (fun i => (z i).base.action) g
    h.home.size h.data.size h.home.gens hp)
  intro i
  dsimp only [First.Factor.visible]
  rw [(z i).same,(z i).target]
  rfl

theorem Seen.lifted {b : α → Board} (h : Seen Γ b)
    (V : ∀ i, Node (b i).z.y.x) (v : PermList Γ (fun i => Affine.visible (V i))) :
    Scan.Batch Γ (fun i => ((b i).z.D.generators (V i).gens).map
      ((b i).z.base.action.prod (b i).τ.toPerm)) := by
  let D := fun i => (b i).z.D
  have col : Scan.Batch Γ (fun i => (D i).base.gens.map
      ((D i).base.action.prod (b i).τ.toPerm)) := by
    apply Word.congr h.columns
    intro i
    dsimp only [D]
    rw [(b i).z.same]
    rfl
  have names : PermList Γ (fun i => (V i).gens.map (D i).target) := by
    apply Word.congr v
    intro i
    dsimp only [D]
    rw [(b i).z.target]
    rfl
  have op := First.Joint.Lift.generators_word D (fun i => (b i).τ)
    (fun i => (V i).gens) h.home.size h.data.size h.n h.toReady.projection col names
  apply Word.congr op
  intro i
  dsimp only [D]
  rw [(b i).z.same]

namespace StageView

variable {x : α → Stage} (h : StageView Γ x)

include h

theorem lifted : First.Quartic.LowerOps.Data Γ (fun i => (x i).job) := by
  refine ⟨⟨h.home.size,h.n,Cap.fixed_power h.data.size 14,?_,?_,h.toSeen.columns⟩,h.grid⟩
  · exact h.toSeen.lifted (fun i => (x i).B) h.low
  · exact h.toSeen.lifted (fun i => (x i).U) h.high

theorem m : Num Γ (fun i => (x i).m) := h.lifted.parents
theorem reps : Num Γ (fun i => (x i).L.reps.length) := h.lifted.count

end StageView

end GI.Quartic.TableRAM.Lifted.Cover


