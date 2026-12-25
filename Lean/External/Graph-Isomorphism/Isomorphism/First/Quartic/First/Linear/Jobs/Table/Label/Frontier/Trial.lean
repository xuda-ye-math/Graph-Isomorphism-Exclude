module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Board
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Impose
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Gather

@[expose] public section

/-!
# Trying a target in a subset

Absent columns return the empty answer without issuing requests.
Present columns read precisely the entry indexed by the smaller
subset, then intersect it with the selected matrix cell.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Subsets

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Terminal
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Label.Frontier

namespace Board

variable (T : Board) (z : T.State) (x : Fin T.m) (Y : Finset (Fin T.m))

abbrev tryAt := trial T.D.S T.D.x.r T.D.x.t T.D.hd T.c z x Y
abbrev row := entry T.D.S T.D.x.r T.D.x.t T.D.hd T.c z x Y

end Board

namespace View

variable {α : Type} {Γ : Context α} {T : α → Board} (h : View Γ T)
    {z : ∀ i, (T i).State} (hz : Word Γ (fun i => (T i).memo (z i)))
    (x : ∀ i, Fin (T i).m) (Y : ∀ i, Finset (Fin (T i).m))
    (hx : Num Γ (fun i => (x i).val)) (hY : Num Γ (fun i => (address (Y i)).val))

include h hz hx hY

theorem trial (y : ∀ i, Fin (T i).m) (hy : Num Γ (fun i => (y i).val))
    (live : Permit Γ (fun i => (T i).D) (fun i => (T i).tryAt (z i) (x i) (Y i) (y i))) :
    RunsAt Γ (fun i => (T i).D) (fun i => (T i).tryAt (z i) (x i) (Y i) (y i)) := by
  have mem := memberWord (Y := Y) (i := y) h.m h.count hY hy
  have test : Num Γ (fun i => bit (y i ∈ Y i)) := by
    apply (mem.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
    intro i
    simp only [List.headD_cons,decide_eq_true_eq]
    split
    · exact (bit_true ‹_›).symm
    exact (bit_false ‹_›).symm
  apply Plays.cases test
  · let e := @Subtype.val α (fun i => y i ∈ Y i)
    have k : View (Γ.reindex e) (T ∘ e) := h.weaken ⟨id,fun _ _ => rfl⟩
    have v := eraseNum (Y := fun i => Y (e i)) (i := fun i => y (e i)) k.m k.count
      (hY.reindex e) (hy.reindex e) (fun i => i.property)
    let a := fun i => (T (e i)).c (x (e i)) (y (e i))
    let b := fun i => z (e i) (Y (e i) \ {y (e i)})
    have eq : (fun i => (T (e i)).tryAt (z (e i)) (x (e i)) (Y (e i)) (y (e i))) =
        (fun i => Scoped.impose (T (e i)).D [a i,b i]) := by
      funext i
      rw [Board.tryAt,Frontier.trial,ite_eq_left (show y (e i) ∈ Y (e i) from i.property)]
    have port := live.reindex e
    change Permit (Γ.reindex e) (fun i => (T (e i)).D)
      (fun i => (T (e i)).tryAt (z (e i)) (x (e i)) (Y (e i)) (y (e i))) at port
    change RunsAt (Γ.reindex e) (fun i => (T (e i)).D)
      (fun i => (T (e i)).tryAt (z (e i)) (x (e i)) (Y (e i)) (y (e i)))
    rw [eq] at port ⊢
    exact k.toData.pair a b port
      (k.cell (fun i => x (e i)) (fun i => y (e i)) (hx.reindex e) (hy.reindex e))
      (k.lookup (z := fun i => z (e i)) (hz.reindex e) (fun i => Y (e i) \ {y (e i)}) v)
  · let e := @Subtype.val α (fun i => ¬ y i ∈ Y i)
    have eq : (fun i => (T (e i)).tryAt (z (e i)) (x (e i)) (Y (e i)) (y (e i))) =
        (fun i => (Query.done none : (T (e i)).D.Cmd)) := by
      funext i
      rw [Board.tryAt,Frontier.trial,ite_eq_right (show y (e i) ∉ Y (e i) from i.property)]
    change RunsAt (Γ.reindex e) (fun i => (T (e i)).D)
      (fun i => (T (e i)).tryAt (z (e i)) (x (e i)) (Y (e i)) (y (e i)))
    rw [eq]
    exact Plays.done (Word.bit _ false)

theorem entry (live : Permit Γ (fun i => (T i).D) (fun i => (T i).row (z i) (x i) (Y i))) :
    RunsAt Γ (fun i => (T i).D) (fun i => (T i).row (z i) (x i) (Y i)) := by
  apply h.toData.gather h.m (fun i => (T i).tryAt (z i) (x i) (Y i)) live
  intro β Δ e inc y hy port
  exact (h.weaken inc).trial (z := fun i => z (e i))
    (hz.pull e inc.port inc.value) (fun i => x (e i)) (fun i => Y (e i))
    (hx.pull e inc.port inc.value) (hY.pull e inc.port inc.value) y hy port

end View

end GI.Quartic.TableRAM.Primitive.Labelled.Subsets

