module

public import GITheory.LogSquared.Models.Basis
public import GITheory.LogSquared.Models.Compare

@[expose] public section

/-!
# Locating a successful central quotient among the four matrix families
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open _root_.CFSG.Open

variable [DecidableEq T]

/-- The candidate table and a decision procedure for central classes are
inputs. A positive result gives executable lookups in both directions. -/
def Hit (u : List T) (G : Type) [Group G] : Prop :=
  ∀ [DecidableEq (Central G)] (w : List G), (∀ g, g ∈ w) →
    ∃ R, compareCover u w = some R ∧
      ∃ p : G →* T, project R = ⇑p ∧ Function.Surjective p ∧ p.ker = Subgroup.center G ∧
        (∀ t, p (lift R w t) = t) ∧ (∀ t g, g ∈ fiber R w t ↔ p g = t)

theorem hit {u : List T} (hu : ∀ x, x ∈ u) (h : Complete u)
    {G : Type} [Group G] [Finite G] (e : Central G ≃* T) : Hit u G := by
  intro _ w hw
  obtain ⟨R,hR⟩ := compare_complete h hw e
  exact ⟨R,hR,compare_sound hu hw hR⟩

def Located (u : List T) (F : Type) [Field F] (b : Parameter) : Prop :=
  Hit u SL(b.m,F) ∨
  (∃ n, b.m = 2*n ∧ Hit u (StatedSp n F)) ∨
  (∃ r, b.a = r*2 ∧ Hit u (StatedSU b.m (b.p^r) F)) ∨
  (∀ [DecidableEq F] (s : List F), (∀ x, x ∈ s) →
    ∃ A ∈ formCandidates s b.m, Hit u (Simple.ClassicalBridge.matrixOmega (quadratic A)))

theorem locate {u : List T} (hu : ∀ x, x ∈ u) (hc : Complete u) (h : Named T) :
    ∃ b ∈ parameters (Nat.card T), ∃ (F : Type) (_ : Field F) (_ : Finite F),
      Nat.card F = b.p^b.a ∧ Sizes T F b.m ∧ Located u F b := by
  cases h with
  | @linear n p r F _ _ hp _ hr hf e hs =>
    exact ⟨_,hs.parameter hp.out hr hf,F,inferInstance,inferInstance,hf,hs,
      .inl (hit hu hc e)⟩
  | @symplectic n p r F _ _ hp _ hr hf e hs =>
    exact ⟨_,hs.parameter hp.out hr hf,F,inferInstance,inferInstance,hf,hs,
      .inr (.inl ⟨n,rfl,hit hu hc e⟩)⟩
  | @unitary n p r F _ _ hp _ hr hf e hs =>
    rw [← pow_mul] at hf
    exact ⟨_,hs.parameter hp.out (by omega) hf,F,inferInstance,inferInstance,hf,hs,
      .inr (.inr (.inl ⟨r,rfl,hit hu hc e⟩))⟩
  | @orthogonal p r F V _ _ hp _ _ _ _ hr hf Q hb e hs =>
    refine ⟨_,hs.parameter hp.out hr hf,F,inferInstance,inferInstance,hf,hs,
      .inr (.inr (.inr ?_))⟩
    intro _ s hall
    obtain ⟨A,hA,⟨w⟩⟩ := polar_model hall hb e
    exact ⟨A,hA,hit hu hc w⟩

theorem search [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {u : List T}
    (h : CFSG) (ha : ¬ Simple.NaturalAlternating T)
    (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T) :
    Cheap T ∨ ∃ b ∈ parameters u.length, ∃ (F : Type) (_ : Field F) (_ : Finite F),
      Nat.card F = b.p^b.a ∧ Sizes T F b.m ∧ Located u F b := by
  rw [hun]
  exact (recognition h ha hu hun).imp_right fun hw => locate hu hw.2 hw.1.named

end GI.LogSquared.Models

