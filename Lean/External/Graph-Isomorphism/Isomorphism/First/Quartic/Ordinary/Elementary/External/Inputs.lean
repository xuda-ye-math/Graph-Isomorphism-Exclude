module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Origin
public import GIMachine.Quartic.Elimination.Lift

@[expose] public section

/-!
# Reading the origin and its translated target on the top

The successful solve exposes the exact origin selected by elimination.
The two rows below use the same ordered probes as the input.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x)

include h

theorem originFlag :
    Num Γ (fun i => bit ((x i).origin.isSome = true)) := by
  apply Word.congr (h.origin.iteTop (Num.const Γ 1).ones (Num.const Γ 0).ones)
  intro i
  dsimp only
  cases (x i).origin with
  | none => rw [Option.isSome_none,bit_false Bool.false_ne_true]; rfl
  | some => rw [Option.isSome_some,bit_true rfl]; rfl

variable (v : ∀ i, (M i).V) (hv : ∀ i, (x i).origin = some (v i))

include hv

theorem originRow :
    Word Γ (fun i => Elimination.row (M i).coords.tests (v i)) := by
  apply (h.origin.drop (Num.const Γ 1)).congr
  intro i
  rw [hv]
  rfl

theorem shiftedRow :
    Word Γ (fun i => Elimination.row (M i).coords.tests ((x i).target + v i)) := by
  have hz := Elimination.zero_row (fun i => (M i).coords.tests) h.width
  have hy := Elimination.sub_row h.prime hz (h.originRow v hv)
  exact (Elimination.sub_row h.prime h.target hy).congr fun i => by rw [zero_sub,sub_neg_eq_add]

end GI.RAM.First.Quartic.Inflation.Affine.Data
