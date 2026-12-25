module

public import GIE.Machine.Loop

@[expose] public section

/-!
# Callable programs with an intrinsic input size

The degree is a cost parameter. A program that needs it must read it
from the word or compute it. Reindexing changes only the proof family.
-/

namespace GIE.Machine

open GI GI.RAM GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

universe u v

def Routine {ι : Type u} (k : ℕ) (d : ι → ℕ) (x y : ι → Bits) :=
  Implements k (fun i => (x i).length) d x y

namespace Routine

variable {ι : Type u} {κ : Type v} {N d e : ι → ℕ} {x y z t : ι → Bits} {j k : ℕ}

theorem poly (h : Transform x y) : Routine k d x y :=
  transform h (.input _ _)

theorem length (h : Routine k d x y) :
    Paid (fun i => (x i).length) d (fun i => (y i).length) :=
  output_paid h (.input _ _)

theorem cost (h : Routine k d x y) (size : Paid N d (fun i => (x i).length)) :
    Implements k N d x y := by
  obtain ⟨p,a,b,r⟩ := h
  obtain ⟨a',b',t⟩ := size.change_size a b
  exact ⟨p,a',b',fun i s hs c => (r i s hs c).mono (t i)⟩

theorem resize (h : Implements k N d x y) (size : Paid (fun i => (x i).length) d N) :
    Routine k d x y := by
  obtain ⟨p,a,b,r⟩ := h
  obtain ⟨a',b',t⟩ := size.change_size a b
  exact ⟨p,a',b',fun i s hs c => (r i s hs c).mono (t i)⟩

theorem pull (h : Routine k d x y) (f : κ → ι) :
    Routine k (d ∘ f) (x ∘ f) (y ∘ f) := by
  obtain ⟨p,a,b,r⟩ := h
  exact ⟨p,a,b,fun i => r (f i)⟩

theorem limit (h : Routine k d x y) (hj : j ≤ k) : Routine j d x y := by
  obtain ⟨p,a,b,r⟩ := h
  exact ⟨p,a,b,fun i s hs c => r i s (fun l hl => hs l (by omega)) c⟩

theorem raise (h : Routine k d x y) (he : ∀ i, d i ≤ e i) : Routine k e x y := by
  obtain ⟨p,a,b,r⟩ := h
  exact ⟨p,a,b,fun i s hs c => (r i s hs c).mono (LogSquaredBudget.mono le_rfl (he i))⟩

theorem trans (h : Routine k d x y) (h' : Routine k d y z) : Routine k d x z :=
  compose h (h'.cost h.length)

theorem pre (h : Routine k d y z) (a : Transform x y) : Routine k d x z :=
  (poly a).trans h

theorem post (h : Routine k d x y) (a : Transform y z) : Routine k d x z :=
  h.trans (poly a)

theorem congr (h : Routine k d x y) (a : ∀ i, y i = z i) : Routine k d x z :=
  funext a ▸ h

theorem framed (h : Routine (k+1) d x y) (w : ι → Bits) :
    Routine k d (fun i => true :: pair (w i) (x i)) (fun i => true :: pair (w i) (y i)) := by
  let N := fun i => (true :: pair (w i) (x i)).length
  have hx : Paid N d (fun i => (x i).length) := (Paid.input _ _).mono fun i => by
    unfold N
    rw [List.length_cons,pair_length]
    omega
  have hw : Paid N d (fun i => (w i).length) := (Paid.input _ _).mono fun i => by
    unfold N
    rw [List.length_cons,pair_length]
    omega
  obtain ⟨p,a,b,run⟩ := h.cost hx
  have hc : Paid N d (fun i => LogSquaredBudget a b (N i) (d i)) :=
    ⟨a,b,fun _ => le_rfl⟩
  obtain ⟨r,s,fee⟩ := ((((Paid.const N d 33).mul hw).add (.const _ _ 20)).add hc)
  refine ⟨invoke k p,r,s,fun i st hs c => ?_⟩
  simpa only [Deck.resumed,Driver.frame_word,N,pair,frame] using
    (suspend hs c (w i) (run i)).mono (fee i)

theorem keep (h : Routine (k+1) d x y) (w : ι → Bits) :
    Routine k d (fun i => pair (w i) (x i)) (fun i => pair (w i) (y i)) := by
  refine ((h.framed w).pre ?_).post ?_
  · intro α Γ f h
    exact (Formula.Word.bit Γ true).append h
  · intro α Γ f h
    exact (h.drop (Formula.Num.const Γ 1)).congr fun _ => rfl

theorem call (h : Routine (k+1) d x y) (w : ι → Bits) (a : Transform z w)
    (b : Transform z x) : Routine k d z (fun i => pair (w i) (y i)) :=
  (h.keep w).pre fun f hw => writePair (a f hw) (b f hw)

end Routine
end GIE.Machine
