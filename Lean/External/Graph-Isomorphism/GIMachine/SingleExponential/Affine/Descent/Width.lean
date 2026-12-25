module

public import GIMachine.Quartic.Affine.Descent.Width
public import GIMachine.SingleExponential.Affine.Descent.Bounds
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Width and number of local transitions
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.Tables Formula
open GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

variable {i : ℕ}

theorem Problem.fresh_size_singleExponential (z : Problem i) : (fresh z.input).length ≤ width z.singleExponentialCap := by
  have := z.input_bound_singleExponential
  rw [fresh,width,List.length_cons]
  omega

theorem Upper.saved_size_singleExponential (w : Upper i) : w.saved.length ≤ 3*w.z.singleExponentialCap^193+2 := by
  have h := w.z.input_bound_singleExponential
  have g := Size.up w.z.singleExponentialTwo (w.z.rows_bound_singleExponential w.C) (by decide : 30 ≤ 193)
  rw [saved,payload,List.length_cons,pair_length]
  omega

theorem Residual.saved_size_singleExponential (w : Residual i) : w.saved.length ≤ 3*w.z.singleExponentialCap^193+2 := by
  have h := Size.up w.z.singleExponentialTwo w.z.size_bound_singleExponential (by decide : 7 ≤ 193)
  have g := Size.up w.z.singleExponentialTwo (w.z.perm_bound_singleExponential w.b.rep) (by decide : 14 ≤ 193)
  rw [saved,carry,List.length_cons,List.length_append,Codec.nat_length]
  omega

theorem reply_size_singleExponential {s : Bits} (z : Problem i) (a : z.x.Reply)
    (hs : s.length ≤ 3*z.singleExponentialCap^193+2) :
    (pair s (Solvable.reply z.u a.answer)).length ≤ width z.singleExponentialCap := by
  have := Size.up z.singleExponentialTwo (z.reply_bound_singleExponential a) (by decide : 29 ≤ 193)
  rw [pair_length,width]
  omega

theorem Positive.moves_bound_singleExponential (z : Positive i) (D : ∀ d, Procedures d i) :
    3*(z.execution D).nodes ≤ moves z.singleExponentialCap := by
  have := z.node_bound_singleExponential D z.hn
  unfold moves execution
  omega

end GI.RAM.First.Quartic.Inflation.Affine.Descent
