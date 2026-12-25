module

public import GITheory.Group.Ree.Standard

@[expose] public section

/-!
# Bounds for the small Ree family

The concrete matrix realization gives the upper order bound directly.
The central additive subgroup sees every field scalar, so the field
size does not exceed the degree of any faithful permutation action.
-/

namespace GI.Ree

noncomputable def standard (m : ℕ) :=
  group (iterateFrobeniusEquiv (GaloisField 3 (2*m+1)) 3 m)

theorem standard_root (m : ℕ) :
    PowerScalars (standard m) (GaloisField 3 (2*m+1)) 1 := power _

theorem standard_bound (m : ℕ) : Simple.BoundedRoot.{0,0} (standard m) 49 :=
  .of_all (standard_root m) (order _)

end GI.Ree

namespace GI.Simple

universe u v
variable {T : Type u} [Group T] {d : ℕ}

def SmallRee (T : Type u) [Group T] : Prop :=
  ∃ (m : ℕ) (F : Type v) (_ : Field F) (_ : CharP F 3) (_ : Finite F),
    Nat.card F = 3^(2*m+1) ∧ Nonempty (Ree.group (iterateFrobeniusEquiv F 3 m) ≃* T)

theorem SmallRee.bounded (h : SmallRee.{u,v} T) : BoundedRoot.{u,v} T 49 := by
  obtain ⟨m,F,_,_,_,_,⟨e⟩⟩ := h
  exact .of_all ((Ree.power _).map e.toMonoidHom e.injective)
    ((Nat.card_congr e.toEquiv).symm.le.trans (Ree.order _))

theorem SmallRee.order [Finite T] (h : SmallRee.{u,v} T) (hd : EmbedsSym d T) :
    Nat.card T ≤ d^49 := by
  obtain ⟨m,F,_,_,_,_,⟨e⟩⟩ := h
  have hf := hd.field_size ((Ree.power _).map e.toMonoidHom e.injective) (by decide)
  rw [one_mul] at hf
  exact (Nat.card_congr e.toEquiv).symm.le.trans
    ((Ree.order _).trans (Nat.pow_le_pow_left hf _))

end GI.Simple
