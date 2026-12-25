module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Visible

@[expose] public section

/-!
# Returning from the single normalized restriction

An empty log requests the restriction. Its tagged answer either finishes
the comparison immediately or supplies the new final coset of the original
packet. Once the continuation has replied, that second reply is returned
unchanged, including its failure bit.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {E : Encoding D}

namespace Encoding

variable (E : Encoding D) (x : Node B read)

def message (reply : Bits) : List D.Job → Bits
  | [] => Codec.nat.put 0 ++ reply
  | y :: _ => Codec.nat.put 1 ++ E.input y

def next (s : Split x.frame ⊕ D.Normal x) :=
  E.message (Solvable.reply (action (read x.p)) (D.resolve x s))

def step (s : x.Instruction D.Normal c) := E.message (verdict x (D.reply x s))

theorem compare_command (todo : List D.Job) :
    E.machine.command (.compare x) todo = E.next x (D.inspect x) todo := by
  unfold next
  rw [← D.result_eq]
  cases todo <;> rfl

theorem restrict_command (h : D.Normal x) (todo : List D.Job) :
    E.machine.command (.restrict x h) todo = E.step x (D.restrict x h) todo := by
  unfold step
  rw [← D.ruling_eq]
  cases todo <;> rfl

end Encoding

def resume (header first log : Bits) :=
  let l := Replay.body log
  let r := Replay.part l
  if field log 0 = 0 then Codec.nat.put 1 ++ first
  else if field r 0 = 0 then Codec.nat.put 0 ++ Replay.body r
  else if field log 0 = 1 then
    Codec.nat.put 1 ++ (Codec.nat.put 0 ++ (header ++ Replay.body r))
  else Codec.nat.put 0 ++ Replay.part (Replay.rest l)

variable {α : Type} {Γ : Context α}

theorem resume_word {h f l : α → Bits} (hh : Word Γ h) (hf : Word Γ f) (hl : Word Γ l) :
    Word Γ (fun i => resume (h i) (f i) (l i)) := by
  have t := Replay.payload hl
  have r := Replay.leading t
  have follow := Replay.tag 1 (Replay.tag 0 (hh.append (Replay.payload r)))
  have done := Replay.tag 0 (Replay.leading (Replay.suffix t))
  exact Word.iteEq hl.headField (Num.const _ 0) (Replay.tag 1 hf)
    (Word.iteEq r.headField (Num.const _ 0) (Replay.tag 0 (Replay.payload r))
      (Word.iteEq hl.headField (Num.const _ 1) follow done))

namespace Encoding

variable (E : Encoding D) (x : Node B read)

private theorem after (first : Bits) (r : x.Restriction) (seen todo : List D.Job)
    (cut : D.continuation x r = seen ++ todo) :
    resume (E.header x) first (Replay.receipts (verdict x r :: seen.map (output D))) =
      E.message (Solvable.reply (action (read x.p)) (D.restored x r)) todo := by
  cases seen with
  | nil =>
    rw [List.nil_append] at cut
    rw [← cut]
    cases r <;>
      simp only [resume,Replay.receipts,List.length_cons,List.map_nil,List.length_nil,
        List.flatMap_cons,List.flatMap_nil,Replay.body_tag,Replay.part_wrap,field_zero,
        one_ne_zero,ite_false,ite_true,verdict,Contract.continuation,Contract.restored,message]
    all_goals rfl
  | cons y ys =>
    cases r with
    | empty | full => contradiction
    | proper l z hs hz hc =>
      obtain ⟨rfl,tail⟩ := List.cons.inj cut
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp tail.symm
      simp only [resume,Replay.receipts,List.map_cons,List.map_nil,List.length_cons,
        List.length_nil,List.flatMap_cons,List.flatMap_nil,Replay.body_tag,Replay.part_wrap,
        Replay.rest_wrap,field_zero,verdict,Contract.restored,message]
      rfl

theorem resume_eq (h : D.Normal x) (seen todo : List D.Job)
    (cut : D.comparisons x (.inr h) = seen ++ todo) :
    resume (E.header x) (E.input (.restrict x h)) (E.machine.log seen) =
      E.next x (.inr h) todo := by
  cases seen with
  | nil =>
    rw [List.nil_append] at cut
    rw [← cut]
    simp only [resume,Replay.Machine.log,Replay.receipts,List.map_nil,List.length_nil,
      field_zero,ite_true]
    rfl
  | cons y ys =>
    obtain ⟨rfl,tail⟩ := List.cons.inj cut
    exact E.after x _ _ ys todo tail

end Encoding

theorem normal {x : α → Node B read} (v : Visible E Γ x)
    (h : ∀ i, D.Normal (x i)) (hh : Word Γ (fun i => E.normal (x i) (h i)))
    (seen todo : α → List D.Job)
    (cut : ∀ i, D.comparisons (x i) (.inr (h i)) = seen i ++ todo i)
    (log : Archive.Records Γ (output D) seen) :
    Word Γ (fun i => E.next (x i) (.inr (h i)) (todo i)) :=
  (resume_word v.header (v.restrict h hh) log).congr
    fun i => E.resume_eq _ _ _ _ (cut i)

end GI.RAM.Auxiliary.SingleExponential.Adaptive
