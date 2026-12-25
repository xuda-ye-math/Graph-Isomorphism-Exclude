module

public import Isomorphism.LogSquared.CircuitRAM.Machine

@[expose] public section

/-! # Reusing the instruction list with any polynomially encoded group -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Atom
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
namespace Evaluate

variable {α : Type} {Γ : Context α}
    {H : α → Type} [∀ a, Group (H a)] {c : ∀ a, H a → Bits}
    {p : α → List Instruction} {s : ∀ a, List (H a)}

variable (D : Data Γ H c) (inv : Inversion Γ H c)
    (legal : ∀ a, LegalProgram (s a).length (p a))
    (hp : Word Γ (fun a => formatGate.list.put (p a)))
    (hs : Num Γ (fun a => (s a).length)) (w : Word Γ (store c s))

include D inv legal hp hs w

theorem evaluate :
    Word Γ (store c (fun a => run (s a) (p a))) := by
  have k : Num Γ (fun a => (p a).length) :=
    hp.headField.congr (fun a => field_zero (p a).length ((p a).flatMap formatGate.put))
  let u := fun a i => memory (c a) (s a) (p a) i
  have init : Word Γ (fun a => u a 0) := (Fields.frame_word D.one).append w
  obtain ⟨b,hb,small⟩ := D.size
  have room := (((Num.const _ 1).add hs).add k).mul
    (((Num.const _ 2).mul hb).add (Num.const _ 1))
  have out := Word.iterateFin (v := u) init k (step D inv legal hp) room
    (fun a => usage _ _ _ _ (small a))
  apply out.congr
  intro a
  simp only [u,store,memory,registers,run,List.take_length]

theorem result (y : ∀ a, H a)
    (h : ∀ a, ∃ t, run (s a) (p a) = t ++ [y a]) :
    Word Γ (fun a => c a (y a)) := by
  let i := fun a => (s a).length + (p a).length
  have hp' : Num Γ (fun a => (p a).length) :=
    hp.headField.congr (fun a => field_zero (p a).length ((p a).flatMap formatGate.put))
  have len (a) : (run (s a) (p a)).length = i a + 1 := by
    rw [run,total,List.length_cons,Nat.add_right_comm]
  apply (get (s := fun a => run (s a) (p a)) (c := c) (evaluate D inv legal hp hs w)
    (hs.add hp') (fun a => (len a).symm ▸ Nat.lt_succ_self (i a))).congr
  intro a
  obtain ⟨t,e⟩ := h a
  have sz : t.length = i a := by simpa only [e, List.length_append, List.length_singleton,
    Nat.add_right_cancel_iff] using len a
  change c a ((run (s a) (p a)).getD (i a) 1) = _
  rw [e,← sz]
  simp [List.getD]

end Evaluate

end GI.LogSquared.StraightLine
end
