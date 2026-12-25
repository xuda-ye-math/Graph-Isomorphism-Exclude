module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockRender

@[expose] public section

/-! # Evaluate the fixed-letter predicate from a displayed matrix and vector -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Wide.Wire.CoordinatePlay.PointBoard
variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

def stable {F I : Type} [Field F] [Fintype I] (A : Matrix I I F) (v : I → F) (t : Bool) :=
  ∀ k, (∑ j, (if t then A j k else A k j) * v j) = v k

theorem Grid.stableTest (s : Space Γ u m)
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K}
    {v : ∀ i, Fin (m i) → (u i).K}
    (a : Grid Γ u m A) (w : Line Γ u m v) (t : Bool) :
    Num Γ (fun i => bit (stable (A i) (v i) t)) := by
  cases t
  · apply ((a.mulVec w s).eq w s).congr
    intro i
    exact congrArg bit (propext funext_iff)
  · apply (((a.transpose s).mulVec w s).eq w s).congr
    intro i
    exact congrArg bit (propext funext_iff)

def ranked {F I H : Type} [Field F] [Fintype I] (l : List H) (A : H → Matrix I I F)
    (v : List (I → F)) (b c : ℕ) (t : Bool) :=
  ∃ j : Fin l.length, j.val = b ∧
    ∃ k : Fin v.length, k.val = c ∧ stable (A (l.get j)) (v.get k) t

end GI.LogSquared.Wide.Wire.ModelPlay
end
