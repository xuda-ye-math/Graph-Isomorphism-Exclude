module

public import GITheory.Abelian.Types.Action

@[expose] public section

/-!
# Number and size of the simple types

All simple constituents of a given label have the same dimension. Moving the
label transports that dimension to every other label. The product of the
number of types with this dimension fits in the original module dimension.
-/

noncomputable section

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

def toImage {X : Type*} [AddCommGroup X] [Module F X] {T : Submodule F X}
    (f : V →ₗ[F] X) (h : U.map f = T) : U →ₗ[F] T :=
  (f.comp U.subtype).codRestrict T (fun v => h.le ⟨v.val,v.property,rfl⟩)

theorem toImage_bijective {X : Type*} [AddCommGroup X] [Module F X] {T : Submodule F X}
    {f : V →ₗ[F] X} (h : U.map f = T) (hi : Set.InjOn f (U : Set V)) :
    Function.Bijective (toImage f h) := by
  refine ⟨fun v w he => Subtype.ext (hi v.property w.property (congrArg Subtype.val he)),?_⟩
  intro w
  obtain ⟨v,hv,he⟩ := h.ge w.property
  exact ⟨⟨v,hv⟩,Subtype.ext he⟩

theorem same_dimension [Finite V] (hs : Semisimple ρ H) (a : Index ρ H)
    (hu : Constituent ρ H U) (hU : U ≤ part a)
    (hw : Constituent ρ H W) (hW : W ≤ part a) :
    finrank F U = finrank F W := by
  obtain ⟨A,ha⟩ := isotypic hs a hu hU hw hW
  have hi := (respects_of_mem A.property).injective hu (ha.symm ▸ hw.nonzero)
  exact (LinearEquiv.ofBijective _ (toImage_bijective ha hi)).finrank_eq

/-- A simple submodule used as a witness in proofs. Its dimension and kernel
are independent of this choice. -/
def simple [Finite V] (a : Index ρ H) : Submodule F V :=
  (part_constituent a).choose

theorem simple_spec [Finite V] (a : Index ρ H) :
    Constituent ρ H (simple a) ∧ simple a ≤ part a :=
  (part_constituent a).choose_spec

def degree [Finite V] (a : Index ρ H) : ℕ := finrank F (simple a)

theorem degree_pos [Finite V] (a : Index ρ H) : 0 < degree a :=
  Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (simple_spec a).1.nonzero)

theorem degree_le [Finite V] (a : Index ρ H) : degree a ≤ finrank F (part a) :=
  Submodule.finrank_mono (simple_spec a).2

variable [H.Normal]

theorem degree_eq [Finite V] (hs : ρ.Simple) (a b : Index ρ H) : degree a = degree b := by
  obtain ⟨g,rfl⟩ := transitive H hs a b
  have hu := (simple_spec a).1.conjugate (g := g)
    (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top g)
  have hU : (simple a).map (ρ.act g) ≤ part ((action ρ H).act a g) := by
    rw [← move]
    exact Submodule.map_mono (simple_spec a).2
  exact (ρ.map_dimension (simple a) g).symm.trans
    (same_dimension (semisimple_normal hs H) _ hu hU (simple_spec _).1 (simple_spec _).2)

theorem mass [Finite V] (hs : ρ.Simple) (a : Index ρ H) :
    Nat.card (Index ρ H) * degree a ≤ finrank F V := by
  have := finite_index ρ H
  have hr := ρ.part_index (normalized ρ H) a hs
  rw [LinearRight.index_of_transitive _ (ρ.labels_transitive (normalized ρ H) hs)] at hr
  exact (Nat.mul_le_mul_left _ (degree_le a)).trans hr

theorem mass_div [Finite V] (hs : ρ.Simple) (a : Index ρ H) (w : ℕ) :
    degree a * w ≤ (finrank F V * w) / Nat.card (Index ρ H) := by
  have := finite_index ρ H
  have : Nonempty (Index ρ H) := ⟨a⟩
  apply (Nat.le_div_iff_mul_le Nat.card_pos).mpr
  rw [mul_comm,← mul_assoc]
  exact Nat.mul_le_mul_right _ (mass hs a)

end GI.Abelian.Types
