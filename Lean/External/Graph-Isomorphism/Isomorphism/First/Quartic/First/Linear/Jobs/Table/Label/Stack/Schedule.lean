module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Stack.Flatten

@[expose] public section

/-!
# A fixed schedule with the exact request log

Idle steps have empty logs. They run only on a completed tape, so
the duration of the schedule may be chosen before receiving any
answers.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Stack

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels

variable {Q : Type} {E : Step Q} {x z : Bits} {u n B Z : ℕ} {q : List Q}

theorem idle (hz : (stopped z).length ≤ B) (n : ℕ) :
    let l := List.replicate n (Tick.idle (E := E) z)
    Chain (stopped z) B l ∧ tape (stopped z) l 0 = stopped z ∧
      l.flatMap Tick.log = [] := by
  induction n with
  | zero => exact ⟨.nil hz,rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨.step hz ih.2.1.symm ih.1,rfl,ih.2.2⟩

theorem pad {l s : List (Tick E)} (h : Chain z B l) (hs : Chain z B s)
    (he : tape z s 0 = z) : Chain z B (l ++ s) ∧ tape z (l ++ s) 0 = tape z l 0 := by
  induction h with
  | nil _ => exact ⟨hs,he⟩
  | step small link _ ih =>
    exact ⟨.step small (link.trans ih.2.symm) ih.1,rfl⟩

def room (u n Z : ℕ) := Z + 1 + n * (2*u+2)

theorem schedule (h : Trace E u x z q n) (hz : z.length ≤ Z) :
    ∃ l : List (Tick E), Chain (stopped z) (room u n Z) l ∧
      tape (stopped z) l 0 = startAt x [] ∧ l.flatMap Tick.log = q ∧ l.length = n := by
  have cap : (stopped z).length ≤ room u n Z := by
    rw [stopped,List.length_cons,room]
    omega
  obtain ⟨a,ca,ha,eq,la⟩ := prepend h [] [] (.nil cap) rfl
    (show (saved []).length + n * (2*u+2) ≤ room u n Z by rw [saved,List.length_nil,room]; omega)
  rw [List.length_nil,Nat.add_zero] at la
  let s := List.replicate (n-a.length) (Tick.idle (E := E) z)
  obtain ⟨cs,hs,es⟩ := idle (E := E) cap (n-a.length)
  obtain ⟨cb,hb⟩ := pad ca cs hs
  refine ⟨a ++ s,cb,hb.trans ha,?_,?_⟩
  · rw [List.flatMap_append,eq,es,List.flatMap_nil,List.append_nil,List.append_nil]
  rw [List.length_append,List.length_replicate]
  omega

def guard (P : Q → Prop) (E : Step Q) : Step Q :=
  fun x a l => E x a l ∧ ∀ q ∈ l, P q

theorem guarded (h : Trace E u x z q n) (P : Q → Prop) (ok : ∀ j ∈ q, P j) :
    Trace (guard P E) u x z q n := by
  induction h with
  | done hx step => exact .done hx ⟨step,ok⟩
  | tail hx step _ ih =>
    exact .tail hx ⟨step,fun j hj => ok j (List.mem_append_left _ hj)⟩
      (ih fun j hj => ok j (List.mem_append_right _ hj))
  | call hx hk step _ _ child rest =>
    exact .call hx hk
      ⟨step,fun j hj => ok j (List.mem_append_left _ (List.mem_append_left _ hj))⟩
      (child fun j hj => ok j (List.mem_append_left _ (List.mem_append_right _ hj)))
      (rest fun j hj => ok j (List.mem_append_right _ hj))
  | raise _ le ih => exact .raise (ih ok) le

end GI.Quartic.TableRAM.Primitive.Labelled.Stack

