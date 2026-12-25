module

public import GITheory.Group.Classification.Estimate
public import GITheory.Group.Geck.Types
public import GITheory.Group.Wilson.Order
public import GITheory.Group.Suzuki.Twist
public import GITheory.Group.Ree.Order

@[expose] public section

/-!
# A classification input stated through concrete models

The split exceptional cases name a standard Cartan matrix. The
diagram-field cases use the Frobenius on the standard extension and
allow any intermediate subgroup between the derived and fixed
groups. The other three twisted families have small matrix models.

Exhaustion of finite simple groups by these alternatives is a
hypothesis, separate from the verified bounds for the alternatives.
-/

namespace GI.Simple

universe u v

def SplitExceptional (T : Type u) [Group T] : Prop :=
  ∃ (I M N : Type v) (_ : Fintype I) (_ : AddCommGroup M) (_ : AddCommGroup N)
    (P : RootPairing I ℤ M N) (_ : P.IsReduced) (b : P.Base),
    Geck.SplitType b ∧
    ∃ (E : Type v) (_ : Field E) (_ : Finite E) (p : Geck.group b E →* T),
      Function.Surjective p ∧ p.ker ≤ Subgroup.center (Geck.group b E)

def DiagramExceptional (T : Type u) [Group T] : Prop :=
  ∃ (I M N : Type v) (_ : Fintype I) (_ : AddCommGroup M) (_ : AddCommGroup N)
    (P : RootPairing I ℤ M N) (_ : P.IsReduced) (b : P.Base) (D : Geck.Diagram b)
    (p : ℕ) (_ : Fact p.Prime) (m e : ℕ),
    0 < m ∧ Geck.TwistedType b e ∧
    ∃ K : Subgroup (D.standard p m e), commutator (D.standard p m e) ≤ K ∧
      ∃ q : K →* T, Function.Surjective q ∧ q.ker ≤ Subgroup.center K

variable {T : Type u} [Group T]

theorem SplitExceptional.bounded (h : SplitExceptional.{u,v} T) :
    BoundedRoot.{u,v} T (248^2) := by
  obtain ⟨I,M,N,_,_,_,P,_,b,hb,E,_,_,p,hp,hk⟩ := h
  have hi : 0 < b.support.card := by
    rcases hb with h|h|h|h|h <;> rw [h.rank] <;> decide
  obtain ⟨i,_⟩ := Finset.card_pos.mp hi
  let _ : Nonempty I := ⟨i⟩
  exact (Geck.split_bound p hp hk).mono (Nat.pow_le_pow_left hb.size _)

theorem DiagramExceptional.bounded (h : DiagramExceptional.{u,v} T) :
    BoundedRoot.{u,0} T (248^2) := by
  obtain ⟨I,M,N,_,_,_,P,_,b,D,p,_,m,e,hm,hb,K,hK,q,hq,hk⟩ := h
  have he : 0 < e := by rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  exact D.standard_intermediate hm he hb.vertex.1 hb.vertex.2 hK q hq hk hb.size

def ExceptionalModel (T : Type u) [Group T] : Prop :=
  Nat.card T ≤ 2^248 ∨ SuzukiFamily.{u,0} T ∨ SmallRee.{u,0} T ∨
    LargeRee.{u,0} T ∨ SplitExceptional.{u,0} T ∨ DiagramExceptional.{u,0} T

theorem ExceptionalModel.bounded (h : ExceptionalModel T) :
    BoundedRoot.{u,0} T (248^2) := by
  rcases h with h|h|h|h|h|h
  · exact (BoundedRoot.of_small h).mono (by decide)
  · exact h.bounded.mono (by decide)
  · exact h.bounded.mono (by decide)
  · exact h.bounded.mono (by decide)
  · exact h.bounded
  · exact h.bounded

def ExplicitClassification : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalModel T

theorem ExplicitClassification.sizeCase (h : ExplicitClassification.{u})
    (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S] :
    SizeCase S (248^2) :=
  (h S).imp_right (Or.imp_right ExceptionalModel.bounded)

theorem ExplicitClassification.remaining {d : ℕ} (h : ExplicitClassification.{u}) :
    RemainingAut.{u} d 128 ((2*248^2)^2) := by
  intro S _ _ _ _ hd ho ha hl hs hw
  rw [max_self] at ho
  exact (h.sizeCase S).remaining hd ho ha hl hs hw

theorem ExplicitClassification.aut {d : ℕ} (h : ExplicitClassification.{u}) :
    ExceptionalAut.{u} d (max 17408 ((2*248^2)^2)) :=
  h.remaining.aut

end GI.Simple
