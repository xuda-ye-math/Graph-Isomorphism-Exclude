module

public import GIMachine.Quartic.Aligned.Common.Schedule.Iteration.Loop
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# One iteration of the height computation

The machine recovers the current level from the tape header and
checks subgroup containment in the denominator. Only the other
branch asks for a new column.
-/

namespace GI.RAM.Quartic.Aligned.Common.Schedule.Iteration

open Formula First First.Image GI.Height GI.Height.Compute

theorem Task.initial (x : Task) : x.state 0 = Codec.nat.put 0 ++
    Driver.frame ((Codec.permutation x.v.n).list.put (compressGenerators (x.s.map x.v.act))) := by
  rw [Task.state,Task.index,min_eq_left (Nat.zero_le _),Task.packed,x.build_zero,
    Task.record,Task.columns,List.ofFn_succ,List.ofFn_zero,Common.fields,List.flatMap_singleton]
  rw [← x.v.reduce]
  rfl

variable {α : Type} {Γ : Context α} (x : α → Task)

theorem start_word (hn : Num Γ (fun a => (x a).v.n))
    (hr : PermList Γ (fun a => (x a).s.map (x a).v.act)) :
    Word Γ (fun a => (x a).state 0) :=
  ((Word.const _ (Codec.nat.put 0)).append (Fields.frame_word (hr.compressed hn))).congr
    (fun a => (x a).initial.symm)

theorem decode_record (j : α → ℕ) (r : ∀ a, (x a).Stage (j a))
    (h : Word Γ (fun a => (x a).record (r a))) :
    Num Γ j ∧ Word Γ (fun a => (x a).columns (r a)) :=
  ⟨h.headField.congr (fun _ => field_zero _ _),
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)⟩

theorem tick (adv : Advances) (i : α → ℕ) (hn : Num Γ (fun a => (x a).v.n))
    (hk : PermList Γ (fun a => (x a).k.map (x a).v.act))
    (h : Word Γ (fun a => (x a).state (i a))) :
    Word Γ (fun a => (x a).state (i a + 1)) := by
  let j := fun a => (x a).index (i a)
  let r := fun a => (x a).build (j a)
  obtain ⟨hj,hd⟩ := decode_record x j r h
  have hi := (atColumn x j r hd j hj (fun _ => le_rfl)).included hk hn
  have ht : Num Γ (fun a => Image.bit (height (x a).H ≤ i a)) :=
    hi.congr fun a => congrArg Image.bit (propext ((x a).done (i a)))
  apply cases_word (P := fun a => height (x a).H ≤ i a) ht
  · exact (h.reindex _).congr fun a => ((x a.val).stop (i a.val) a.property).symm
  have he := (hj.add (Num.const _ 1)).put.append (adv x j r hn hk hj hd)
  exact (he.reindex _).congr fun a => ((x a.val).next (i a.val) a.property).symm

end GI.RAM.Quartic.Aligned.Common.Schedule.Iteration
