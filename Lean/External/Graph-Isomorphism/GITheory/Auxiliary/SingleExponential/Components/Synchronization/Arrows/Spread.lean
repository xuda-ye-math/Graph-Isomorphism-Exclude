module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Carry

@[expose] public section

/-!
# Propagating one invariant pencil through the child orbit

A single space at a base leaf determines all the tests. The transport
at a product of labels agrees on the commutant, so the propagated
spaces agree for any choice of transporters.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module

theorem rank_transport {F C C' : Type*} [Field F] [Ring C] [Ring C']
    [Algebra F C] [Algebra F C'] (e : C ≃ₐ[F] C') (V : Submodule F C)
    (W : Submodule F C') (h : ∀ t, t ∈ V ↔ e t ∈ W) :
    finrank F V = finrank F W := by
  have he : V.map e.toLinearEquiv.toLinearMap = W := by
    ext y
    obtain ⟨t, rfl⟩ := e.surjective y
    constructor
    · rintro ⟨u, hu, eq⟩
      exact (h t).mp ((e.injective eq : u = t) ▸ hu)
    · exact fun ht => ⟨t, (h t).mpr ht, rfl⟩
  exact (e.toLinearEquiv.ofSubmodules V W he).finrank_eq

theorem rank_center {F C C' : Type*} [Field F] [Ring C] [Ring C']
    [Algebra F C] [Algebra F C'] (e : C ≃ₐ[F] C') :
    finrank F (Subalgebra.center F C) = finrank F (Subalgebra.center F C') :=
  rank_transport e (Subalgebra.center F C).toSubmodule
    (Subalgebra.center F C').toSubmodule fun t => (mem_center_map_iff e t).symm

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}

/-- The one space to compute at a base leaf. -/
structure Seed (A : Demand P R x y d) (z : A.Index) (s : ℕ) where
  T : Submodule F (Corner (A.c z))
  one : 1 ∈ T
  nonscalar : ∃ t ∈ T, t ∉ Subalgebra.center F (Corner (A.c z))
  scalar : ∀ r, r ∈ Subalgebra.center F (Corner (A.c z)) → ∀ t ∈ T, r * t ∈ T
  comm : ∀ t ∈ T, Commutes A.rules z t
  stable : ∀ g (e : A.action.act z g = z) t, t ∈ T ↔ carry A.rules e t ∈ T
  width : finrank F T ≤ finrank F (Subalgebra.center F (Corner (A.c z))) * 2 ^ (8005 * s + 1)

namespace Seed

variable {A : Demand P R x y d} {z : A.Index} (B : Seed A z s)

/-- A different path with the same endpoints gives the same test. -/
theorem independent {w : A.Index} {g h : G} (e : A.action.act z g = w)
    (f : A.action.act z h = w) (t : Corner (A.c w)) :
    carry A.rules e t ∈ B.T ↔ carry A.rules f t ∈ B.T := by
  have transfer (hc : Commutes A.rules w t) :
      carry A.rules e t ∈ B.T ↔ carry A.rules f t ∈ B.T := by
    let k := g * h⁻¹
    have loop : A.action.act z k = z := chain e ((A.action.act_eq_iff z w h).mp f)
    have eq : carry A.rules e t = carry A.rules loop (carry A.rules f t) := by
      rw [← carry_chain A.rules loop f hc,
        carry_label A.rules (inv_mul_cancel_right g h) (chain loop f) e]
    rw [eq]
    exact (B.stable k loop _).symm
  exact ⟨fun ht => (transfer ((carry_commutes A.rules e t).mpr (B.comm _ ht))).mp ht,
    fun ht => (transfer ((carry_commutes A.rules f t).mpr (B.comm _ ht))).mpr ht⟩

variable (r : A.Index → G) (hr : ∀ w, A.action.act z (r w) = w)

def space (w : A.Index) : Submodule F (Corner (A.c w)) :=
  B.T.comap (carry A.rules (hr w)).toLinearMap

theorem mem (w : A.Index) (t : Corner (A.c w)) :
    t ∈ B.space r hr w ↔ carry A.rules (hr w) t ∈ B.T := Iff.rfl

theorem commutes (w : A.Index) (t : Corner (A.c w)) (h : t ∈ B.space r hr w) :
    Commutes A.rules w t :=
  (carry_commutes A.rules (hr w) t).mpr (B.comm _ h)

theorem transport {w u : A.Index} {g : G} (e : A.action.act w g = u)
    (t : Corner (A.c u)) :
    t ∈ B.space r hr u ↔ carry A.rules e t ∈ B.space r hr w := by
  have transfer (hc : Commutes A.rules u t) :
      t ∈ B.space r hr u ↔ carry A.rules e t ∈ B.space r hr w := by
    rw [B.mem, B.mem, ← carry_chain A.rules (hr w) e hc]
    exact B.independent _ _ t
  exact ⟨fun ht => (transfer (B.commutes r hr u t ht)).mp ht,
    fun ht => (transfer ((carry_commutes A.rules e t).mpr (B.commutes r hr w _ ht))).mpr ht⟩

/-- The equivariant system of tests obtained from any transversal of the leaves. -/
def spread : Pencils A s where
  T := B.space r hr
  one w := by rw [B.mem, map_one]; exact B.one
  nonscalar w := by
    obtain ⟨t, ht, hs⟩ := B.nonscalar
    obtain ⟨u, rfl⟩ := (carry A.rules (hr w)).surjective t
    exact ⟨u, ht, fun hu => hs ((mem_center_map_iff _ u).mpr hu)⟩
  scalar w a ha t ht := by
    rw [B.mem, map_mul]
    exact B.scalar _ ((mem_center_map_iff _ a).mpr ha) _ ht
  comm := B.commutes r hr
  stable w _ t := B.transport r hr (w := w) rfl t
  width w := by
    rw [rank_transport (carry A.rules (hr w)) _ B.T (B.mem r hr w),
      rank_center (carry A.rules (hr w))]
    exact B.width

end Seed

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
