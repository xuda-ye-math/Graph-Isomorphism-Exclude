module

public import GIMachine.Quartic.Affine.Principal.Stack

@[expose] public section

/-!
# The stack reproduces recursive assembly

For a subtree with budget k the machine reaches the corresponding
return state in at most 2k steps. At the root, padding with stationary
steps makes the iteration count depend only on the dimension.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

namespace Collect

open GI.Vector.Affine.Frame

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : M.NormalNode}

variable (H : GI.Simple.ExceptionalAut.{0} d a)
    (hs : M.action.Simple) (hn : 0 < M.dimension)

def Reaches (s : Trail M a R K) (k : ℕ) (b : M.Outcome K a R) :=
  ∃ j ≤ 2*k, (step H hs hn)^[j] (.seek s) = .back s b

theorem done (s : Trail M a R K) (k : ℕ) (b : M.Outcome K a R)
    (he : step H hs hn (.seek s) = .back s b) : Reaches H hs hn s (k+1) b :=
  ⟨1,by omega,he⟩

theorem descend (s : Trail M a R K) (k : ℕ) (A : M.Advance K a R)
    (he : step H hs hn (.seek s) = .seek (.push s A))
    {b : M.Outcome A.next a R} (hr : Reaches H hs hn (.push s A) k b) :
    Reaches H hs hn s (k+1) (lift hs hn A b) := by
  obtain ⟨j,hj,hr⟩ := hr
  refine ⟨j+2,by omega,?_⟩
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply,he,hr]
  rfl

theorem reaches (k : ℕ) (K : M.NormalNode) (s : Trail M a R K)
    (hk : M.action.slotDegree K.group ≤ k) :
    Reaches H hs hn s k (Frame.collect H R hs hn k K hk).result := by
  have he := M.commutant_field hs hn
  have : Nontrivial M.V := M.dimension_pos_iff.mp hn
  induction k generalizing K with
  | zero => exact False.elim ((M.action.slotDegree_pos he K.group).not_ge hk)
  | succ k ih =>
    rw [Frame.collect]
    dsimp only
    split
    · next _ hx =>
      apply done
      rw [step,hx]
      rfl
    · next _ hx =>
      apply done
      rw [step,hx]
      rfl
    · next L hx =>
      let A := L.advance (a := a) (R := R) he
      have hf : M.action.slotDegree A.next.group ≤ k :=
        Nat.le_of_lt_succ ((A.strict he hs).trans_le hk)
      have hf' : step H hs hn (.seek s) = .seek (.push s A) := by
        rw [step,hx]
        rfl
      have res := descend H hs hn s k A hf' (ih A.next (.push s A) hf)
      dsimp only [Nat.casesAuxOn,Tally.append]
      dsimp only [A] at res
      cases hy : (Frame.collect H R hs hn k A.next hf).result <;>
        rw [hy] at res <;> exact res
    · next L hx =>
      let A := L.advance (R := R) he hs H
      have hf : M.action.slotDegree A.next.group ≤ k :=
        Nat.le_of_lt_succ ((A.strict he hs).trans_le hk)
      have hf' : step H hs hn (.seek s) = .seek (.push s A) := by
        rw [step,hx]
        rfl
      have res := descend H hs hn s k A hf' (ih A.next (.push s A) hf)
      dsimp only [Nat.casesAuxOn,Tally.append]
      dsimp only [A] at res
      cases hy : (Frame.collect H R hs hn k A.next hf).result <;>
        rw [hy] at res <;> exact res

theorem complete (R : ℕ) :
    (step H hs hn)^[2 * M.dimension^2] (State.start M a R) =
      .back .empty (assemble hs hn H R).result := by
  have hk : M.action.slotDegree M.initial.group ≤ M.dimension^2 := by
    rw [M.dimension_eq]
    exact M.action.slotDegree_le _
  obtain ⟨j,hj,hr⟩ := reaches (R := R) H hs hn (M.dimension^2) M.initial .empty hk
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hj
  rw [hl,Nat.add_comm j,Function.iterate_add_apply,State.start,hr,
    Function.iterate_fixed (fixed H hs hn _)]
  rfl

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
