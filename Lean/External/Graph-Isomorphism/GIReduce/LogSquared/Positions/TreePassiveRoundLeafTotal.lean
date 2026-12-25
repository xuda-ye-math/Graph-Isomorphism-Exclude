module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLeafSize

@[expose] public section

/-!
# Reserve the solvable leaf work for each occurrence in the terminal list
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

theorem leaves_bounded (K : PanelKit p) (ht : 0 < t) (k j : ℕ) (hj : j+k = 8) :
    History.Bounded (leaves (ℓ := ℓ) (W := W) K ht k j hj) := by
  induction k generalizing j with
  | zero =>
    have h : j = 8 := by omega
    subst j
    intro Y _ _ z v hs U _ _ _ _ d hd
    let _ : Group.IsSolvable v.envelope.image := hs
    change d ∈ (v.lastCalls v.envelope v.start U).map (fun _ => v.d) at hd
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd
    exact le_rfl
  | succ k ih =>
    exact frame_sizes K ht (rounds K.main ht (K.engine ℓ) k (j+1) (by omega))
      (leaves (W := W) (ℓ := ℓ) K ht k (j+1) (by omega))
      (ih (j+1) (by omega))

variable {r C m : ℕ} {α : Type} (A : InitialFamily p r C)
    (x : Cyclic (ZMod p) (Full A.T Y) m α) (K : PanelKit p)
    (hs : Group.IsSolvable (perm x.incl).toPerm.range)

theorem InitialFamily.terminal_size :
    ∀ d ∈ A.terminalList x K hs, d ≤ m := by
  let v := A.instanceOf x
  let S := firstState v A.prime A.small (A.tuned x) rfl
  exact leaves_bounded K S.window.threshold 8 0 rfl v hs (panelBases v) (fun _ => S)
    (initial_round v rfl) (by omega) 1

theorem InitialFamily.terminal_work :
    ((A.terminalList x K hs).map leafBound).sum ≤
      m^2 * 2^((terminalRate C + entryRate C) * (A.widthSum+r^2)) * leafBound m := by
  refine (List.sum_le_length_nsmul _ (leafBound m) ?_).trans ?_
  · intro y hy
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    have h := A.terminal_size x K hs d hd
    unfold leafBound
    gcongr
  rw [smul_eq_mul,List.length_map]
  exact Nat.mul_le_mul_right _ (A.terminal_count x K hs)

end Passive

end Mixed
end GI.LogSquared.Positions
end

