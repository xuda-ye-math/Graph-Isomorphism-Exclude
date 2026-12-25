module

public import GIMachine.First.Affine.Chart.Basic

@[expose] public section

/-!
# The local permutation on alternating letters

The search uses the presentation of the chosen factor. Its hit is
independent of the charge attached to the finder. We decode the
conjugation by a factor normalizer in the recovered natural action.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Job

open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Recognition GI.Tables.Label

variable (z : Job) {a : ℕ} (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
  (hs : ¬ z.Small a)

def presentation : Presentation z.x.b z.d z.w.K z.w.T :=
  z.w.byOrder z.hd (aut z.d z.hd).order (Nat.lt_of_not_ge hs)

def sample : Sample z.w.T z.d :=
  (z.presentation aut hs).sample (z.presentation aut hs).search.hit

def size : ℕ :=
  letI := z.w.equality
  (z.sample aut hs).points.length

def natural : z.w.T ≃* Decode.Alt (z.size aut hs) :=
  letI := z.w.equality
  (z.sample aut hs).recognize

theorem enough : 7 ≤ z.size aut hs :=
  letI := z.w.equality
  le_trans (by decide : 7 ≤ 9) (z.sample aut hs).size.1

def letters (g : z.x.P) (hf : z.w.moved g = z.w.T) : Equiv.Perm (Fin (z.size aut hs)) :=
  Decode.decode (z.enough aut hs)
    (((z.natural aut hs).symm.trans (z.turn g hf)).trans (z.natural aut hs))

end GI.RAM.First.Affine.Chart.Job
