module

public import GIReduce.Vector.Affine.Principal.Collect
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Trace

@[expose] public section

/-!
# Every successful centralizer collection selects its perfect factors

The trace follows the executable recursion. On a restriction no packing
is returned, so the next homogeneous frame will start its own trace.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {a R : ℕ} {K : N.NormalNode}

def Outcome.selected : N.Outcome K a R → Prop
  | .packed B => Nonempty (Selection B)
  | .restrict _ => True

variable [DecidableEq P]

theorem Outcome.selected_append [Nontrivial N.V]
    (he : IsField (N.action.intertwiners ⊤)) (hs : N.action.Simple)
    (A : N.Advance K a R) {S : SlotFamily N} {b : ℕ} (s : StepSelection A S b)
    (B : N.Packing A.next a R) (ht : (Outcome.packed B).selected) :
    (Outcome.packed (Packing.prepend he hs A B)).selected := by
  obtain ⟨z⟩ := (show Nonempty (Selection B) from ht)
  exact ⟨⟨S.append z.family,b+z.abelian,.prepend he hs A B s z.trace⟩⟩

theorem collect_selection (h : Simple.ExceptionalAut.{0} d a) (R : ℕ)
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    (k : ℕ) (K : N.NormalNode) (hk : N.action.slotDegree K.group ≤ k) :
    (collect h R hs hn k K hk).result.selected := by
  have he := N.commutant_field hs hn
  have := N.dimension_pos_iff.mp hn
  induction k generalizing K with
  | zero => exact False.elim ((N.action.slotDegree_pos he _).not_ge hk)
  | succ k ih =>
    rw [collect]
    dsimp only [Nat.casesAuxOn,Tally.append]
    split
    · rename_i hc _
      exact ⟨⟨SlotFamily.empty N,0,.finish he hc⟩⟩
    · exact True.intro
    · rename_i u _
      let A : N.Advance K a R := u.advance he
      have hh := ih A.next (Nat.le_of_lt_succ ((A.strict he hs).trans_le hk))
      split
      · rename_i B hB
        rw [hB] at hh
        exact Outcome.selected_append he hs A (.abelian u he) B hh
      · exact True.intro
    · rename_i u _
      let A : N.Advance K a R := u.advance he hs h
      have hh := ih A.next (Nat.le_of_lt_succ ((A.strict he hs).trans_le hk))
      split
      · rename_i B hB
        rw [hB] at hh
        exact Outcome.selected_append he hs A (.perfect u he hs h) B hh
      · exact True.intro

theorem assemble_selection (hs : N.action.Simple) (hn : 0 < N.dimension)
    (h : Simple.ExceptionalAut.{0} d a) (R : ℕ) :
    (assemble hs hn h R).result.selected :=
  collect_selection h R hs hn _ N.initial (by rw [N.dimension_eq]; exact N.action.slotDegree_le _)

end GI.Vector.Affine.Frame
