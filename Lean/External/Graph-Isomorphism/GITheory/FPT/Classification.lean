module

public import GITheory.Group.Classification.Bridge.Small.Elementary
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

@[expose] public section

/-!
# Classification premise for fixed-parameter tractability

The premise is the covering direction of the classification of finite simple groups.
The classical and exceptional branches use the concrete models in this library.
The last branch uses the twenty-six indexed finite presentations of Tau Ceti. There
is no assertion that every presentation is simple or finite. Only an isomorphism
to the particular finite simple group in question can enter a proof.
-/

namespace GI

open Simple

/-- The only external mathematical hypothesis in the target theorem.
The universe is fixed to that of groups acting on finite ordinals. -/
def CFSG : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
    (∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) ∨
    (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
    ClassicalFamily T ∨
    SuzukiFamily.{0,0} T ∨ SmallRee.{0,0} T ∨ LargeRee.{0,0} T ∨
    SplitExceptional.{0,0} T ∨ DiagramExceptional.{0,0} T ∨
    (∃ i : TauCeti.SporadicName, Nonempty (T ≃* i.Group))

namespace CFSG

/-- The sporadic alternative introduces a fixed-index witness, with no numerical
order hypothesis. -/
def Sporadic (T : Type) [Group T] : Prop :=
  ∃ i : TauCeti.SporadicName, Nonempty (T ≃* i.Group)

/-- Pass to a perfect simple factor. The two alternating groups below degree seven
satisfy the small-order alternative by the formula for the alternating group.
Every other nonsporadic branch already has the corresponding local model. -/
theorem alternatives (h : CFSG) (T : Type) [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] :
    (NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalModel T) ∨ Sporadic T := by
  rcases (h T).resolve_left SmallBridge.no_cyclic with ha | hc | hs | hr | hw | he | hd | hi
  · exact Or.inl (SmallBridge.of_alternating ha)
  · exact Or.inl (Or.inr (Or.inl hc))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hs))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hd)))))))
  · exact Or.inr hi

end CFSG
end GI

