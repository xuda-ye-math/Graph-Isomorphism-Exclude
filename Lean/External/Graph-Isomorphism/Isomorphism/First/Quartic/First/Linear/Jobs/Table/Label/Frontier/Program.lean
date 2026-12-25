module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.History
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold

@[expose] public section

/-!
# The subset program

A bounded fold over the source positions carries one cache row.
The last read selects the full subset. The empty matrix executes no
step and returns the initial answer at its only address.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Subsets

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Terminal
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Label.Frontier

theorem Board.zero_entry (T : Board) (j : Fin (2^T.m)) :
    (if j.val = 0 then T.D.wire (Orbit.start T.D.base) else [false]) =
      T.D.wire (T.cache 0 (mask j)) := by
  simp only [Board.cache_zero,Label.Frontier.empty,← zero_address,mask_rank]
  split <;> rfl

namespace View

variable {α : Type} {Γ : Context α} {T : α → Board} (h : View Γ T)

include h

theorem initial : Word Γ (fun i => (T i).memo ((T i).cache 0)) := by
  let n := fun i => 2^(T i).m
  let f := fun i (j : Fin (n i)) => (T i).D.wire ((T i).cache 0 (mask j))
  have he : Word (Γ.bindFin n) (fun j => f j.1 j.2) :=
    (Word.iteEq (Num.finIndex Γ n) (Num.const _ 0) (h.toData.start.liftFin n)
      (Word.bit _ false)).congr (fun j => (T j.1).zero_entry j.2)
  refine (h.count.put.append (Word.tabulateFin h.count (f := f) he)).congr (fun i => ?_)
  rw [Board.memo,Place.vector_eq,List.ofFn_eq_map,List.flatMap_def]

theorem readFinal (w : Word Γ (fun i => (T i).memo ((T i).cache (T i).m))) :
    Word Γ (fun i => (T i).D.out (T i).task) := by
  let Y := fun i => (Finset.univ : Finset (Fin (T i).m))
  have hf : Num Γ (fun i => (address (Y i)).val) :=
    (h.count.sub (Num.const Γ 1)).congr (fun i => (full_address (T i).m).symm)
  apply (h.lookup (z := fun i => (T i).cache (T i).m) w Y hf).congr
  intro i
  exact congrArg (T i).D.wire (T i).full_answer

theorem program (live : Permit Γ (fun i => (T i).D) (fun i => (T i).task)) :
    RunsAt Γ (fun i => (T i).D) (fun i => (T i).task) := by
  let l := fun i j => (T i).D.visible ((T i).step j)
  let u := fun i j => (T i).memo ((T i).cache j)
  have turn : Fold.Turn Γ (fun i => (T i).m) l u := by
    intro β Δ e inc j hj old
    have k := h.weaken inc
    let y := fun i => (T (e i)).rowIndex (j i)
    have hy : Num Δ (fun i => (y i).val) := k.m.sub (hj.add (Num.const Δ 1))
    have port := (live.weaken inc).restrict
      (fun i => (T (e i)).D.used ((T (e i)).step (j i)))
      (fun i => (T (e i)).step_used (j i))
    exact (k.fill (z := fun i => (T (e i)).cache (j i).val) old y hy port).congr
      (fun _ => rfl) (fun i => ((T (e i)).cache_next (j i)).symm)
  have scan := Plays.fold (u := u) (p := l) h.initial h.m turn h.bound
    (fun i j _ => (T i).memo_length _ ((T i).small_cache j))
  have res := scan.finish (v := fun i => (T i).D.out (T i).task) (by
    intro β e w
    exact (h.weaken (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩).readFinal w)
  apply res.congr _ (fun _ => rfl)
  intro i
  change _ = ((T i).D.log (T i).task).flatMap (T i).D.x.script
  rw [← Board.full_log,List.flatMap_assoc]
  rfl

end View

end GI.Quartic.TableRAM.Primitive.Labelled.Subsets

