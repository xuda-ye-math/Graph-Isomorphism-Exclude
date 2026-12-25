module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Trial

@[expose] public section

/-!
# Preparation of a child packet using the local port

Every cell is a conjunction of three computed conditions. The
exact list of issued calls follows the same row-major traversal
as the mathematical definition of the auxiliary grid.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}
    {x : α → Stage r a}

namespace StageView

variable (h : StageView Γ x) {b : ∀ i, Fin (x i).job.p.count} {u : ∀ i, (x i).job.H}
    {j : ∀ i, (x i).job.L.Index}

include h

theorem grid_program (hb : Num Γ (fun i => (b i).val))
    (hu : Scan.Table Γ (fun i => (x i).job.v (u i)))
    (hj : Num Γ (fun i => (j i).val))
    (live : SessionPort.Plain Γ (fun i => (x i).Work.x)
      (fun i => (x i).Work.used ((x i).impose (b i) (u i) (j i)))) :
    Plays Γ (fun i => (x i).Work.visible ((x i).impose (b i) (u i) (j i)))
      (fun i => ((x i).sub (b i) (u i) (j i)).grid) := by
  have ht := h.lifted.target (j := j) (u := u) hu hj
  apply Labelled.Clusters.matrix_program (p := fun i => (x i).Work) h.reps
    (fun i => (x i).inner (b i) (u i) (j i)) live
  intro β Δ e inc l k hl hk permit
  have v := h.weaken inc
  have w := v.lifted.constraints (a := fun i => b (e i))
    (u := fun i => (x (e i)).target (u (e i)) (j (e i)))
    (i := l) (j := k) (hb.pull e inc.port inc.value) (ht.pull e inc.port inc.value) hl hk
  exact v.toReady.wide.impose
    (fun i => (x (e i)).terms (b (e i)) (u (e i)) (j (e i)) (l i) (k i)) permit w

theorem prepare (hb : Num Γ (fun i => (b i).val))
    (hu : Scan.Table Γ (fun i => (x i).job.v (u i)))
    (hj : Num Γ (fun i => (j i).val))
    (live : SessionPort.Plain Γ (fun i => (x i).Work.x)
      (fun i => (x i).Work.used ((x i).impose (b i) (u i) (j i)))) :
    Plays Γ (fun i => (x i).Work.visible ((x i).impose (b i) (u i) (j i)))
      (fun i => ((x i).sub (b i) (u i) (j i)).packet.encode) := by
  apply (h.grid_program (b := b) (u := u) (j := j) hb hu hj live).finish
  intro β e grid
  exact (h.home.size.reindex e).put.append ((h.reps.reindex e).put.append
    (Word.append (Word.reindex h.lifted.conjColumns e) grid))

end StageView


end GI.Quartic.TableRAM.Primitive.Abelian

