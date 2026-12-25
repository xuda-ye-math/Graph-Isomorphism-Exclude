module

public import GITheory.Abelian.Types.Charge

@[expose] public section

/-!
# Equivariance of the support relation

A witness on one local module can be conjugated and then followed by an
isomorphism to the chosen simple representative at the new component.
No equivariant choice of a representative in every component is required.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable {M : Type*} [AddCommGroup M] [Module F M] {σ : LinearRight F G M}
    {A : Submodule F M} {f : M →ₗ[F] V} {I : Type*} [H.Normal]

theorem stable_move (h : StableOn σ H A) (g : G) :
    StableOn σ H (A.map (σ.act g)) := by
  rintro k hk _ ⟨x,hx,rfl⟩
  refine ⟨_,h (g*k*g⁻¹) (Subgroup.Normal.conj_mem k hk g) x hx,?_⟩
  rw [← σ.act_mul,← σ.act_mul,inv_mul_cancel_right]

theorem Respects.move (h : Respects σ ρ H A f) (g : G) :
    ∃ t : M →ₗ[F] V, Respects σ ρ H (A.map (σ.act g)) t ∧
      (A.map (σ.act g)).map t = (A.map f).map (ρ.act g) := by
  let t := (ρ.act g).comp (f.comp (σ.act g⁻¹))
  have he (x : M) : t (σ.act g x) = ρ.act g (f x) := by
    dsimp only [t,LinearMap.comp_apply]
    rw [show σ.act g⁻¹ (σ.act g x) = x from σ.vectors.act_inv x g]
  refine ⟨t,?_,?_⟩
  · rintro k hk _ ⟨x,hx,rfl⟩
    rw [he,← σ.act_mul,show g*k = g*k*g⁻¹*g from (inv_mul_cancel_right _ _).symm,
      σ.act_mul,he,h _ (Subgroup.Normal.conj_mem k hk g) _ hx,
      ← ρ.act_mul,← ρ.act_mul,inv_mul_cancel_right]
  · apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(he x).symm⟩
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,he x⟩

variable [Finite V]

theorem Occurs.move (hs : Semisimple ρ H) {S : Submodule F M} {a : Index ρ H}
    (h : Occurs σ S a) (g : G) :
    Occurs σ (S.map (σ.act g)) ((action ρ H).act a g) := by
  obtain ⟨A,hA,ha,f,hf,he⟩ := h
  obtain ⟨t,ht,hm⟩ := hf.move g
  rw [he] at hm
  have hu := (simple_spec a).1.conjugate (g := g)
    (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top g)
  have hU : (simple a).map (ρ.act g) ≤ part ((action ρ H).act a g) := by
    rw [← Types.move]
    exact Submodule.map_mono (simple_spec a).2
  obtain ⟨b,hb⟩ := isotypic hs _ hu hU (simple_spec _).1 (simple_spec _).2
  refine ⟨_,Submodule.map_mono hA,stable_move ha g,b.val.comp t,
    ht.comp (respects_of_mem b.property) le_top,?_⟩
  rw [Submodule.map_comp,hm,hb]

/-- A family of local layers with a specified quotient of a submodule of
their sum. The family need not be direct for the support bound. -/
structure Layer (σ : LinearRight F G M) (ρ : LinearRight F G V)
    (H : Subgroup G) (I : Type*) where
  piece : I → Submodule F M
  slots : RightAction G I
  stable : ∀ i, StableOn σ H (piece i)
  moves : ∀ i g, (piece i).map (σ.act g) = piece (slots.act i g)
  source : Section σ (⨆ i, piece i) ρ H

namespace Layer

variable (L : Layer σ ρ H I)

abbrev Support (a : Index ρ H) := {i // Occurs σ (L.piece i) a}

theorem transport (hs : Semisimple ρ H) (a : Index ρ H) (i : I) (g : G) :
    Occurs σ (L.piece i) a ↔ Occurs σ (L.piece (L.slots.act i g)) ((action ρ H).act a g) := by
  constructor
  · intro h
    rw [← L.moves]
    exact h.move hs g
  · intro h
    have ht := h.move hs g⁻¹
    rwa [L.moves,L.slots.act_inv,RightAction.act_inv] at ht

def supportEquiv (hs : Semisimple ρ H) (a : Index ρ H) (g : G) :
    L.Support a ≃ L.Support ((action ρ H).act a g) where
  toFun i := ⟨_,(L.transport hs a i.val g).mp i.property⟩
  invFun j := ⟨_,(L.transport hs a (L.slots.act j.val g⁻¹) g).mpr
    (by rw [L.slots.inv_act]; exact j.property)⟩
  left_inv i := Subtype.ext (L.slots.act_inv i.val g)
  right_inv j := Subtype.ext (L.slots.inv_act j.val g)

theorem support_card (hs : ρ.Simple) (a b : Index ρ H) :
    Nat.card (L.Support a) = Nat.card (L.Support b) := by
  obtain ⟨g,rfl⟩ := transitive H hs a b
  exact Nat.card_congr (L.supportEquiv (semisimple_normal hs H) a g)

omit [H.Normal] in
theorem support_pos [Finite I] (a : Index ρ H) : 0 < Nat.card (L.Support a) := by
  obtain ⟨i,hi⟩ := L.source.support L.stable a
  have : Nonempty (L.Support a) := ⟨i,hi⟩
  exact Nat.card_pos

end Layer

end GI.Abelian.Types
