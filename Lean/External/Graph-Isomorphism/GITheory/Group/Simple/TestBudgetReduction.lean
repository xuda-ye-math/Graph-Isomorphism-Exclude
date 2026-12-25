module

public import GITheory.Group.Simple.TestBudget

@[expose] public section

/-!
# Reducing a general test budget to doubly transitive actions

In the doubly transitive case the proof supplies an induction
hypothesis on every action of smaller degree. This permits repeated
restrictions to several point stabilizers when their final cost
fits the original budget.
-/

namespace GI.RightAction.TestBudget

open GI.Primitive

universe u v w

def Smaller (f : ℕ → ℕ) (T : Type w) [Group T] (n : ℕ) : Prop :=
  ∀ {A Y : Type u} [Group A] [Finite Y] (σ : RightAction A Y) (q : A →* T),
    Nat.card Y < n → Function.Surjective q → σ.toPerm.ker ≤ q.ker →
      σ.TestWithin q (f (Nat.card Y))

def DoubleCase (f : ℕ → ℕ) (T : Type w) [Group T] : Prop :=
  ∀ {Y : Type u} [Fintype Y] (H : Subgroup (Equiv.Perm Y)),
    (action H).Primitive → Double H →
      ∀ q : H →* T, Function.Surjective q → (action H).TestWithin q (f (Nat.card Y))

def MinimalCase (f : ℕ → ℕ) (T : Type w) [Group T] : Prop :=
  ∀ {Y : Type u} [Fintype Y] (H : Subgroup (Equiv.Perm Y)),
    (action H).Primitive → Double H →
      ∀ q : H →* T, Function.Surjective q → Smaller.{u,w} f T (Nat.card Y) →
        (action H).TestWithin q (f (Nat.card Y))

variable {T : Type w} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    {f : ℕ → ℕ} (hf : TestBudget f)
include hf

theorem reduce_to_minimal_same (base : MinimalCase.{u,w} f T)
    {G X : Type u} [Group G] [Finite X] (ρ : RightAction G X)
    (p : G →* T) (hp : Function.Surjective p) (hk : ρ.toPerm.ker ≤ p.ker) :
    ρ.TestWithin p (f (Nat.card X)) := by
  have ih : Smaller.{u,w} f T (Nat.card X) := by
    intro A Y _ _ σ q _ hq hk'
    exact reduce_to_minimal_same base σ q hq hk'
  rcases primitive_or_partition p hp hk with h | ⟨r,hr,hb,ht⟩
  · let _ := Fintype.ofFinite X
    apply TestWithin.of_range ρ p hp hk
    intro q hq
    let H := ρ.toPerm.range
    by_cases hd : Double H
    · exact base H h.range hd q hq ih
    by_cases hs : ∀ x, Function.Surjective (q.comp ((action H).stabilizer x).subtype)
    · obtain ⟨a,b,x,hn,hker⟩ := small_neighbor h.range hd q hs
      have hsmall : Nat.card (Link H a b x) < Nat.card X := by
        change 2 * Nat.card (Link H a b x) ≤ Nat.card X at hn
        have := h.nontrivial
        have := Nat.card_pos (α := X)
        omega
      have htest := ih (linkAction H a b x) _ hsmall (hs x) hker
      exact hf.add_point (action H) x _ q Subtype.val hn (fun _ _ he => Subtype.ext he) htest
    · unfold Function.Surjective at hs
      push Not at hs
      obtain ⟨x,t,ht⟩ := hs
      exact (TestWithin.singleton x t (fun g hg => ht ⟨g,hg⟩)).mono (hf.positive x)
  rcases ((inferInstance : hr.kernel.Normal).map p hp).eq_bot_or_eq_top with hkill | hfull
  · have hsmall := blocks_smaller hb
    have htest := ih (ρ.onBlocks r hr) p hsmall hp ((Subgroup.map_eq_bot_iff _).mp hkill)
    apply TestWithin.mono _ (hf.mono hsmall.le)
    apply TestWithin.lift (MonoidHom.id G) Quotient.out (fun _ => rfl) _ htest
    intro g y hy
    have he := onBlocks_mk hr y.out g
    rw [Quotient.out_eq,hy,Quotient.out_eq] at he
    exact he
  · obtain ⟨i,hi,hi'⟩ := hr.block_quotient p hk hfull
    have hsmall := block_smaller ht i
    have htest := ih (hr.onBlock i) _ hsmall hi hi'
    exact (TestWithin.block (hr.setwise i) (hr.onBlock i) Subtype.val (hr.setwise_of_fix i)
      (fun _ _ he => Subtype.ext he) htest).mono (hf.mono hsmall.le)
termination_by Nat.card X

theorem reduce_to_minimal (base : MinimalCase.{u,w} f T)
    {G : Type v} [Group G] {X : Type u} [Finite X] (ρ : RightAction G X)
    (p : G →* T) (hp : Function.Surjective p) (hk : ρ.toPerm.ker ≤ p.ker) :
    ρ.TestWithin p (f (Nat.card X)) := by
  apply TestWithin.of_range ρ p hp hk
  intro q hq
  apply hf.reduce_to_minimal_same base _ q hq
  rw [toPerm_ofPerm,MonoidHom.ker_eq_bot _ ρ.toPerm.range.subtype_injective]
  exact bot_le

theorem reduce_to_double (base : DoubleCase.{u,w} f T)
    {G : Type v} [Group G] {X : Type u} [Finite X] (ρ : RightAction G X)
    (p : G →* T) (hp : Function.Surjective p) (hk : ρ.toPerm.ker ≤ p.ker) :
    ρ.TestWithin p (f (Nat.card X)) :=
  hf.reduce_to_minimal (fun H h hd q hq _ => base H h hd q hq) ρ p hp hk

end GI.RightAction.TestBudget
