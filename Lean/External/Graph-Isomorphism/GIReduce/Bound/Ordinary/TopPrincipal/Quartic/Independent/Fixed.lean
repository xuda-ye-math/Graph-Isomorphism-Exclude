module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Native
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.FromSystem

@[expose] public section

/-!
# Adding the fixed elementary slots

The new slots contribute identity maps even when there are no moving
slots at all. The equations for them are ordinary commutation equations.
-/

noncomputable section

namespace GI.Vector.Coordinates.Independent

open GI.FiniteAlgebra Module Equiv PiTensorProduct
open scoped TensorProduct

variable {F G U I : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {π : G →* Perm I}
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

namespace Route

variable (w : Route π) (J : Type)

def extend : Route (Join.extend π J) where
  source := Equiv.sumCongr w.source (Equiv.refl J)
  letter := Sum.elim w.letter (fun _ => 1)
  place i := by
    cases i with
    | inl x => exact congrArg Sum.inl (w.place x)
    | inr => rfl

variable {J} {W : I ⊕ J → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (S : Decompose.System ρ (Join.extend π J) W)

theorem solves_extend (T : End F U) :
    (w.extend J).Solves S T ↔
      (∀ x b, b ∈ (S.f (.inl (w.source x))).range → T*b = ρ.onEnd.act (w.letter x) b * T) ∧
      (∀ j b, b ∈ (S.f (.inr j)).range → T*b = b*T) := by
  have one (b : End F U) : ρ.onEnd.act 1 b = b := by
    rw [ρ.onEnd.act_one]
  constructor
  · intro h
    refine ⟨fun x => h (.inl x),fun j b hb => ?_⟩
    exact (h (.inr j) b hb).trans (congrArg (fun a => a*T) (one b))
  rintro ⟨ha,hb⟩ (x|j)
  · exact ha x
  intro b h
  exact (hb j b h).trans (congrArg (fun a => a*T) (one b).symm)

end Route

end GI.Vector.Coordinates.Independent

