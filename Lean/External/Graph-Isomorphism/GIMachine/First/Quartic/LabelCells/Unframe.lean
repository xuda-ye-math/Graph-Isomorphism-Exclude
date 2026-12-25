module

public import GIMachine.First.Quartic.LabelStack.Queue
public import GIMachine.First.Quartic.Restriction.Unpack

@[expose] public section

/-!
# Reading an ordered batch of replies with no count field

After one scan of each prefix, any nonempty suffix contributes one
to the frame count. This remains valid for an empty packet and for
empty payloads. A second scan copies each payload without its frame.
-/

namespace GI.RAM.First.Quartic.LabelCells

open Formula Labels
open LabelStack (frames frames_count)
open Restriction (skip skip_many skip_frame)

section
variable {I : Type} (w : I → Bits) (l : List I)

theorem remaining (i : ℕ) : skip^[i] (frames w l) = frames w (l.drop i) := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases l with
    | nil =>
      rw [List.drop_nil]
      have h := ih []
      rw [List.drop_nil] at h
      exact h
    | cons a l =>
      rw [frames,List.flatMap_cons,skip_frame,List.drop_succ_cons]
      exact ih l

theorem tally (n : ℕ) (hn : l.length ≤ n) :
    (∑ i ∈ Finset.range n, (1 - (1 - (skip^[i] (frames w l)).length))) = l.length := by
  induction n generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    rw [he]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    cases l with
    | nil =>
      simp only [remaining,List.drop_nil]
      simp [frames]
    | cons a l =>
      have e := ih l (by rw [List.length_cons] at hn; omega)
      have hp := frames_count w (a :: l)
      have hskip : skip (frames w (a :: l)) = frames w l := by
        rw [frames,List.flatMap_cons,skip_frame]
        rfl
      simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,hskip]
      rw [e,List.length_cons]
      rw [List.length_cons] at hp
      omega

theorem frame_at (i : Fin l.length) :
    ∃ t, skip^[i.val] (frames w l) = pair (w (l.get i)) t := by
  rw [remaining,List.drop_eq_getElem_cons i.isLt,LabelStack.frames_cons]
  exact ⟨_,rfl⟩

end

section
variable {α : Type} {Γ : Context α} {I : α → Type} {w : ∀ a, I a → Bits}
    {l : ∀ a, List (I a)}

theorem frames_num (h : Word Γ (fun a => frames (w a) (l a))) :
    Num Γ (fun a => (l a).length) := by
  have hn := (skip_many h.lift (Num.index Γ)).length
  have one := Num.const Γ.bind 1
  exact (h.length.sum' (one.sub (one.sub hn))).congr fun a =>
    tally (w a) (l a) _ (frames_count _ _)

theorem frames_join (h : Word Γ (fun a => frames (w a) (l a))) :
    Word Γ (fun a => Codec.nat.put (l a).length ++ (l a).flatMap (w a)) := by
  have hn := frames_num h
  refine hn.put.append (Restrict.flatMap_word (l := l) (f := w) hn ?_)
  let n := fun a => (l a).length
  choose tail ht using fun z : Σ a, Fin (n a) => frame_at (w z.1) (l z.1) z.2
  exact (readPair ((skip_many (h.liftFin n) (Num.finIndex Γ n)).congr ht)).1

end

end GI.RAM.First.Quartic.LabelCells
