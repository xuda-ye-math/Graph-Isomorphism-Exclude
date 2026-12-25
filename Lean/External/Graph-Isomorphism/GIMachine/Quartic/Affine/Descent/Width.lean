module

public import GIMachine.Quartic.Affine.Descent.Machine
public import GIMachine.Quartic.Affine.Descent.Bounds
public import GIMachine.First.Stage.Price

@[expose] public section

/-!
# Width and number of local transitions

An upper frame stores the original input and the cut. A lower frame
stores only one numbered permutation and the permutation degree.
The bound applies to every single instruction, independently of the
saved stack below the current frame.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.Tables Formula
open GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

def width (n : ℕ) := 10*n^193 + 20

def moves (n : ℕ) := 6*n^6

theorem width_poly : Poly width :=
  ((Poly.const 10).mul (Stage.power Poly.input 193)).add (Poly.const 20)

theorem moves_poly : Poly moves :=
  (Poly.const 6).mul (Stage.power Poly.input 6)

variable {i : ℕ}

theorem Problem.fresh_size (z : Problem i) : (fresh z.input).length ≤ width z.cap := by
  have := z.input_bound
  rw [fresh,width,List.length_cons]
  omega

theorem Upper.saved_size (w : Upper i) : w.saved.length ≤ 3*w.z.cap^193+2 := by
  have h := w.z.input_bound
  have g := Size.up w.z.two (w.z.rows_bound w.C) (by decide : 30 ≤ 193)
  rw [saved,payload,List.length_cons,pair_length]
  omega

theorem Residual.saved_size (w : Residual i) : w.saved.length ≤ 3*w.z.cap^193+2 := by
  have h := Size.up w.z.two w.z.size_bound (by decide : 7 ≤ 193)
  have g := Size.up w.z.two (w.z.perm_bound w.b.rep) (by decide : 14 ≤ 193)
  rw [saved,carry,List.length_cons,List.length_append,Codec.nat_length]
  omega

theorem push_size {s : Bits} {n : ℕ} (hs : s.length ≤ 3*n^193+2) :
    (save s).length ≤ width n := by
  rw [save,GI.RAM.First.Affine.Control.lower,GI.RAM.First.Affine.Control.tag,
    List.length_cons,List.length_cons,List.length_cons,Driver.frame_length,width]
  omega

theorem reply_size {s : Bits} (z : Problem i) (a : z.x.Reply)
    (hs : s.length ≤ 3*z.cap^193+2) :
    (pair s (Solvable.reply z.u a.answer)).length ≤ width z.cap := by
  have := Size.up z.two (z.reply_bound a) (by decide : 29 ≤ 193)
  rw [pair_length,width]
  omega

theorem Positive.moves_bound (z : Positive i) (D : ∀ d, Procedures d i) :
    3*(z.execution D).nodes ≤ moves z.cap := by
  have := z.node_bound D z.hn
  unfold moves execution
  omega

end GI.RAM.First.Quartic.Inflation.Affine.Descent
