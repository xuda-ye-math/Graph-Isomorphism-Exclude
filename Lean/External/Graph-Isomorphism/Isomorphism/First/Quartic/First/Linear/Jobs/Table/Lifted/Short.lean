module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Scan
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Matched

@[expose] public section

/-!
# A short block in a visible hierarchy

The actual degree bound controls the branch. The larger degree of the
numbered group is used only to type its physical wreath question.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Blocks GI.RAM.First.Blocks.Greedy
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

namespace Target

variable {x : Instance} (z : Target x)

theorem failure (h : z.focus.q ≤ x.d) (e : z.focus.permutation = none) :
    z.job = .charge z.price (.done none) := by
  rw [z.dispatch_eq,dispatch,Row.Enumeration.dispatch,dite_eq_left h,Layer.align]
  split
  · rfl
  · rename_i m hm
    exact (Option.some_ne_none _ (hm.symm.trans e)).elim

theorem success (h : z.focus.q ≤ x.d) (π : Perm z.focus.q)
    (e : z.focus.permutation = some π) :
    z.job = .charge z.price (z.focus.send (h.trans x.hk) (z.focus.grid.success e)) := by
  rw [z.dispatch_eq,dispatch,Row.Enumeration.dispatch,dite_eq_left h,Layer.align]
  split
  · rename_i hn
    exact (Option.some_ne_none _ (e.symm.trans hn)).elim
  · rename_i m hm
    have eq : m = π := Option.some.inj (hm.symm.trans e)
    subst π
    rfl

end Target

namespace Given

variable {α : Type} {Γ : Context α} {x : α → Instance} {z : ∀ i, Target (x i)}

theorem matched (h : Given Γ x z) : Word Γ (fun i => (z i).focus.matched) := by
  let v := fun i => (z i).focus.instanceData
  have w : Word Γ (fun i => (v i).wire) := h.raw
  have front := leading_word w
  have body := body_word w
  have t := walk_word w
  apply (t.iteTop ((Word.bit Γ true).append
    (front.append ((current_word t).append body))) (Word.bit _ false)).congr
  intro i
  exact (emitReply_eq (v i)).trans (congrArg (Greedy.reply (v i)) (z i).focus.foundMatching)

theorem missing (h : Given Γ x z) : Num Γ (fun i => Image.bit ((z i).focus.permutation = none)) :=
  emptyBit (z := fun i => (z i).focus.permutation) (fun i => Greedy.reply (z i).focus.instanceData)
    h.matched (fun _ => rfl) (fun _ _ => rfl)

theorem send (data : Given Γ x z) (h : ∀ i, (z i).focus.q ≤ (x i).d)
    (π : ∀ i, Perm (z i).focus.q) (e : ∀ i, (z i).focus.permutation = some (π i))
    (live : Ready Γ (fun i => (x i).session) (fun i =>
      (z i).focus.send ((h i).trans (x i).hk) ((z i).focus.grid.success (e i)))) :
    Executes Γ (fun i => (x i).session) (fun i =>
      (z i).focus.send ((h i).trans (x i).hk) ((z i).focus.grid.success (e i))) := by
  let a := fun i => (z i).focus.grid.success (e i)
  let hd := fun i => (h i).trans (x i).hk
  have word : Word Γ (fun i => ((z i).focus.filled (a i)).encode) := by
    apply (data.matched.drop (Num.const Γ 1)).congr
    intro i
    rw [(z i).focus.witness (π i) (e i)]
    rfl
  let r := fun i => (z i).focus.wreath (hd i) (a i)
  let w := fun i => (z i).focus.request (hd i) (a i)
  have view := Blocks.readable word
  have pack := wreathPacket (fun i => (x i).R) r live.degree data.arity live.gens
    ((Blocks.left_word view).congr (fun i => (z i).focus.left (a i)))
    ((Blocks.right_word view).congr (fun i => (z i).focus.right (a i)))
  have call := live.port (Δ := Γ) id id (fun _ _ => rfl) w (fun _ => List.mem_cons_self ..) pack
  have done := Plays.finish call
    (v := fun i => (x i).session.result ((z i).focus.send (hd i) (a i))) (by
      intro β f ans
      exact wreathRecover (fun i => (x (f i)).R) (fun i => r (f i))
        (live.degree.reindex f) (data.arity.reindex f)
        (fun i => (x (f i)).f (w (f i))) ans)
  exact Plays.congr done (fun i => ((z i).focus.one _ _).symm) (fun _ => rfl)

theorem short (data : Given Γ x z) (h : ∀ i, (z i).focus.q ≤ (x i).d)
    (live : Ready Γ (fun i => (x i).session) (fun i => (z i).job)) :
    Executes Γ (fun i => (x i).session) (fun i => (z i).job) := by
  apply Plays.option (z := fun i => (z i).focus.permutation) data.missing
  · intro β e miss
    apply Plays.congr (Plays.done (Word.bit (Γ.reindex e) false))
    · intro i
      dsimp only
      rw [(z (e i)).failure (h (e i)) (miss i)]
      rfl
    · intro i
      dsimp only
      rw [(z (e i)).failure (h (e i)) (miss i)]
      rfl
  intro β e π found
  let a := fun i => (z (e i)).focus.grid.success (found i)
  have eq := fun i => (z (e i)).success (h (e i)) (π i) (found i)
  have port := (live.reindex e).restrict (fun i => (x (e i)).session.used
    ((z (e i)).focus.send ((h (e i)).trans (x (e i)).hk) (a i))) (by
      intro i w hw
      dsimp only
      rw [eq i]
      exact hw)
  have call := (data.reindex e).send (fun i => h (e i)) π found port
  apply Plays.congr call
  · intro i
    dsimp only
    rw [eq i]
    rfl
  · intro i
    dsimp only
    rw [eq i]
    rfl

end Given

end GI.Quartic.TableRAM.Lifted
