module

public import GIReduce.LogSquared.Coordinates.Retention
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.JoinedScheme

@[expose] public section

/-!
# The selected moving slots and their original singleton labels
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

variable {G X : Type} [Group G] {Y : X → Type} [∀ i, AddCommGroup (Y i)]
    [∀ i, Module E (Y i)] {M : TensorMotion E Y G}
    (T : SimpleSlots M)

structure Moving where
  rows : ∀ x, Option (LineTable E (Fourth E (Y x)))
  keep : ∀ x, T.C x → rows x = none
  arrows : ∀ g x, Aligned (M.lift g x) (rows (M.π g x)) (rows x)

namespace Moving

variable {T} (P : Moving T)

theorem uncompressed (x : X) {A : LineTable E (Fourth E (Y x))}
    (h : P.rows x = some A) : ¬ T.C x := by
  intro hx
  rw [P.keep x hx] at h
  contradiction

theorem original_singleton (x : X) (h : ¬ T.C x) (a b : (T.pieces x).four.I) :
    a = b := by
  funext i
  exact T.ext x fun hx => False.elim (h hx)

theorem original_whole (x : X) (h : ¬ T.C x) (a : (T.pieces x).four.I) :
    Function.Injective ((T.pieces x).four.q a) := by
  intro u v he
  apply (T.pieces x).four.joint
  funext b
  rw [original_singleton x h b a]
  exact he

variable [DecidableEq E]

theorem no_repetition (x : X) {A : LineTable E (Fourth E (Y x))}
    (h : P.rows x = some A) (a b : (T.pieces x).four.I × A.Index)
    (he : LinearMap.ker (A.read a.2) = LinearMap.ker (A.read b.2)) : a = b :=
  Prod.ext (original_singleton x (P.uncompressed x h) _ _) (A.kernels he)

end Moving
end

end GI.LogSquared.Coordinates

