module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Trial

@[expose] public section

/-!
# Enumerating the next cache row

The address order is exactly the request order of the mathematical
fill. The encoding includes the complete row cardinality and every
option tag, even for failed targets.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Subsets

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Terminal
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Label.Frontier

namespace Board

variable (T : Board) (z : T.State) (x : Fin T.m)

def fill := Collect.fill none (T.row z x) (masks T.m)

theorem fill_output :
    T.memo ((T.fill z x).run T.D.x.f) =
      Codec.nat.put (2^T.m) ++ (List.finRange (2^T.m)).flatMap
        (fun j => T.D.out (T.row z x (mask j))) := by
  have h : (T.fill z x).run T.D.x.f = (fun Y => (T.row z x Y).run T.D.x.f) :=
    funext fun Y => Collect.at_index none (T.row z x) _ _ (present Y)
  rw [h,memo,Place.vector_eq]

theorem fill_log : T.D.log (T.fill z x) =
    (List.finRange (2^T.m)).flatMap (fun j => T.D.log (T.row z x (mask j))) := by
  rw [Place.log,fill,Collect.requests,← masks_order,List.flatMap_map]

theorem fill_used (j : Fin (2^T.m)) (q : T.D.x.Request)
    (h : T.D.used (T.row z x (mask j)) q) : T.D.used (T.fill z x) q := by
  change q ∈ T.D.log _
  rw [fill_log]
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,h⟩

end Board

variable {α : Type} {Γ : Context α} {T : α → Board}

theorem View.fill (h : View Γ T) {z : ∀ i, (T i).State}
    (hz : Word Γ (fun i => (T i).memo (z i))) (x : ∀ i, Fin (T i).m)
    (hx : Num Γ (fun i => (x i).val))
    (live : SessionPort.Plain Γ (fun i => (T i).D.x)
      (fun i => (T i).D.used ((T i).fill (z i) (x i)))) :
    Plays Γ (fun i => (T i).D.visible ((T i).fill (z i) (x i)))
      (fun i => (T i).memo (((T i).fill (z i) (x i)).run (T i).D.x.f)) := by
  let l := fun i j => (T i).D.visible ((T i).row (z i) (x i) (mask j))
  let y := fun i j => (T i).D.out ((T i).row (z i) (x i) (mask j))
  have batch : Batch.Cells Γ l y := by
    intro β Δ e r val j hj
    have inc : Inclusion Γ Δ e := ⟨r,val⟩
    apply (h.weaken inc).entry (z := fun i => z (e i)) (hz.pull e r val)
      (fun i => x (e i)) (fun i => mask (j i)) (hx.pull e r val)
      (hj.congr (fun i => congrArg Fin.val (mask_rank (j i)).symm))
    exact (live.weaken inc).restrict _ (fun i => (T (e i)).fill_used (z (e i)) (x (e i)) (j i))
  apply (Plays.vector h.count batch).congr _ (fun i => ((T i).fill_output _ _).symm)
  intro i
  change _ = ((T i).D.log ((T i).fill (z i) (x i))).flatMap (T i).D.x.script
  rw [Board.fill_log,List.flatMap_assoc]

end GI.Quartic.TableRAM.Primitive.Labelled.Subsets

