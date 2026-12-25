module

public import GIMachine.Quartic.Affine.Descent.Width
public import GIMachine.Enumeration.Affine.Descent.Bounds
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Width and number of local transitions
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.Tables Formula
open GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

variable {i : ℕ}

theorem Problem.fresh_size_enumeration (z : Problem i) : (fresh z.input).length ≤ width z.enumerationCap := by
  have := z.input_bound_enumeration
  rw [fresh,width,List.length_cons]
  omega

theorem Upper.saved_size_enumeration (w : Upper i) : w.saved.length ≤ 3*w.z.enumerationCap^193+2 := by
  have h := w.z.input_bound_enumeration
  have g := Size.up w.z.enumerationTwo (w.z.rows_bound_enumeration w.C) (by decide : 30 ≤ 193)
  rw [saved,payload,List.length_cons,pair_length]
  omega

theorem Residual.saved_size_enumeration (w : Residual i) : w.saved.length ≤ 3*w.z.enumerationCap^193+2 := by
  have h := Size.up w.z.enumerationTwo w.z.size_bound_enumeration (by decide : 7 ≤ 193)
  have g := Size.up w.z.enumerationTwo (w.z.perm_bound_enumeration w.b.rep) (by decide : 14 ≤ 193)
  rw [saved,carry,List.length_cons,List.length_append,Codec.nat_length]
  omega

theorem reply_size_enumeration {s : Bits} (z : Problem i) (a : z.x.Reply)
    (hs : s.length ≤ 3*z.enumerationCap^193+2) :
    (pair s (Solvable.reply z.u a.answer)).length ≤ width z.enumerationCap := by
  have := Size.up z.enumerationTwo (z.reply_bound_enumeration a) (by decide : 29 ≤ 193)
  rw [pair_length,width]
  omega

theorem Positive.moves_bound_enumeration (z : Positive i) (D : ∀ d, Procedures d i) :
    3*(z.execution D).nodes ≤ moves z.enumerationCap := by
  have := z.node_bound_enumeration D z.hn
  unfold moves execution
  omega

end GI.RAM.First.Quartic.Inflation.Affine.Descent
