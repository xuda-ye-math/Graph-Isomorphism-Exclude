module

public import GITheory.Abelian.Types.Support
public import Mathlib.Algebra.Algebra.Prod

@[expose] public section

/-!
# A joint operator test for supporters

Use the image of the group algebra on the source and target together.
The order of the subgroup never enters the dimension of this algebra.
A type occurring on a local subquotient must vanish under every joint
operator that annihilates the local subspace.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable {M : Type*} [AddCommGroup M] [Module F M] {σ : LinearRight F G M}
    {A S : Submodule F M} {f : M →ₗ[F] V}

abbrev Pairs (F M V : Type*) [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup V] [Module F V] := End F M × End F V

def pair (σ : LinearRight F G M) (ρ : LinearRight F G V) (g : G) : Pairs F M V :=
  (σ.act g,ρ.act g)

def operators (σ : LinearRight F G M) (ρ : LinearRight F G V) (H : Subgroup G) :=
  Algebra.adjoin F (Set.range (fun g : H => pair σ ρ g.val))

theorem pair_mem (σ : LinearRight F G M) (ρ : LinearRight F G V) {g : G} (hg : g ∈ H) :
    pair σ ρ g ∈ operators σ ρ H :=
  Algebra.subset_adjoin ⟨⟨g,hg⟩,rfl⟩

theorem pair_mul (σ : LinearRight F G M) (ρ : LinearRight F G V) (g h : G) :
    pair σ ρ (g*h) = pair σ ρ h * pair σ ρ g :=
  Prod.ext (σ.act_mul_op g h) (ρ.act_mul_op g h)

theorem pair_one (σ : LinearRight F G M) (ρ : LinearRight F G V) :
    pair σ ρ 1 = 1 := Prod.ext σ.act_one_op ρ.act_one_op

variable {T : Pairs F M V}

theorem first_stable (ht : T ∈ operators σ ρ H) (h : StableOn σ H S) :
    ∀ x ∈ S, T.1 x ∈ S := by
  induction ht using Algebra.adjoin_induction with
  | mem T hm =>
    obtain ⟨g,rfl⟩ := hm
    exact h _ g.property
  | algebraMap c => exact fun _ hx => S.smul_mem c hx
  | add A B _ _ ih jh => exact fun _ hx => S.add_mem (ih _ hx) (jh _ hx)
  | mul A B _ _ ih jh => exact fun _ hx => ih _ (jh _ hx)

theorem second_stable (ht : T ∈ operators σ ρ H) (h : StableOn ρ H U) :
    ∀ x ∈ U, T.2 x ∈ U := by
  induction ht using Algebra.adjoin_induction with
  | mem T hm =>
    obtain ⟨g,rfl⟩ := hm
    exact h _ g.property
  | algebraMap c => exact fun _ hx => U.smul_mem c hx
  | add A B _ _ ih jh => exact fun _ hx => U.add_mem (ih _ hx) (jh _ hx)
  | mul A B _ _ ih jh => exact fun _ hx => ih _ (jh _ hx)

theorem Respects.operators (h : Respects σ ρ H A f) (ha : StableOn σ H A)
    (ht : T ∈ operators σ ρ H) : ∀ x ∈ A, f (T.1 x) = T.2 (f x) := by
  induction ht using Algebra.adjoin_induction with
  | mem T hm =>
    obtain ⟨g,rfl⟩ := hm
    exact h _ g.property
  | algebraMap c => exact fun x _ => map_smul f c x
  | add B C _ _ ih jh =>
    intro x hx
    exact (map_add f _ _).trans (congrArg₂ (· + ·) (ih x hx) (jh x hx))
  | mul B C _ hc ih jh =>
    intro x hx
    exact (ih _ (first_stable hc ha x hx)).trans (congrArg B.2 (jh x hx))

theorem commutes (ht : T ∈ operators σ ρ H) (b : ρ.intertwiners H) :
    T.2 * b.val = b.val * T.2 := by
  induction ht using Algebra.adjoin_induction with
  | mem T hm =>
    obtain ⟨g,rfl⟩ := hm
    exact (ρ.intertwines_iff _ _).mp b.property _ g.property
  | algebraMap c => exact Algebra.commutes _ _
  | add B C _ _ ih jh => rw [Prod.snd_add,add_mul,ih,jh,mul_add]
  | mul B C _ _ ih jh => rw [Prod.snd_mul,mul_assoc,jh,← mul_assoc,ih,mul_assoc]

def Passes (σ : LinearRight F G M) (S : Submodule F M) (a : Index ρ H) : Prop :=
  ∀ T ∈ operators σ ρ H, S ≤ T.1.ker → part a ≤ T.2.ker

theorem Occurs.passes [Finite V] (hs : Semisimple ρ H) {a : Index ρ H}
    (h : Occurs σ S a) : Passes σ S a := by
  obtain ⟨A,hA,ha,f,hf,he⟩ := h
  intro T ht hk
  have hu (x : V) (hx : x ∈ simple a) : T.2 x = 0 := by
    obtain ⟨v,hv,rfl⟩ := he.ge hx
    rw [← hf.operators ha ht v hv,LinearMap.mem_ker.mp (hk (hA hv)),map_zero]
  rw [← hull_eq hs a (simple_spec a).1 (simple_spec a).2]
  refine iSup_le fun b => ?_
  rintro _ ⟨x,hx,rfl⟩
  change (T.2 * b.val) x = 0
  rw [commutes ht,mul_apply_eq_comp,hu _ hx,map_zero]

end GI.Abelian.Types
