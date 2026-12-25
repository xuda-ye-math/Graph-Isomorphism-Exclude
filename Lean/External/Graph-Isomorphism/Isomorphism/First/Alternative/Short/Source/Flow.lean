module

public import Isomorphism.First.Alternative.Ordinary.Substitute

@[expose] public section

/-!
# Bounding every outgoing packet of a synchronous source block

A call can replace the input slot by a larger reply. For each actual
call, a common upper bound on these replies and the initial packet
suffices. The saved data register is allowed to have arbitrary contents.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source.Eval

open GI.RAM

variable {X E : Type*} {C : Channel X E} {p : Block} {s t : Stores E}
    {l : List X} {n i B : ℕ}

theorem slot (h : Eval C p s t l n) (a : E) (hi : i ≠ C.saved)
    (first : ((s a).reg i).length ≤ B)
    (replies : ∀ x ∈ l, ((C.reply x a).reg i).length ≤ B) :
    ((t a).reg i).length ≤ B+n ∧
      ∀ x ∈ l, ((C.request x a).reg i).length ≤ B+n := by
  induction h generalizing B with
  | basic run _ =>
    exact ⟨(Driver.register_length (run a) i).trans (Nat.add_le_add_right first _),
      fun x hx => by cases hx⟩
  | call x w =>
    rw [Channel.before,State.set_other _ hi] at first
    rw [Channel.after,State.set_other _ hi]
    refine ⟨(replies x List.mem_cons_self).trans (Nat.le_add_right _ _),?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact first.trans (Nat.le_add_right _ _)
  | seq _ _ left right | step _ _ _ _ left right =>
    obtain ⟨out,ask⟩ := left first fun x hx => replies x (List.mem_append_left _ hx)
    obtain ⟨done,more⟩ := right out fun x hx =>
      (replies x (List.mem_append_right _ hx)).trans (Nat.le_add_right _ _)
    refine ⟨by omega,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with e|e
    · exact (ask x e).trans (by omega)
    · exact (more x e).trans (by omega)
  | branch _ _ ih =>
    obtain ⟨out,ask⟩ := ih first replies
    exact ⟨by omega,fun x hx => (ask x hx).trans (by omega)⟩
  | stop => exact ⟨first.trans (Nat.le_add_right _ _),fun x hx => by cases hx⟩

end GI.Graph.FirstPlans.Alternative.Candidate.Source.Eval
