module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Lines
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Retain
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Unused
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# A short invariant dual line over the original field

No simplicity or scalar extension is necessary. The numerical
bound includes both the cost of retained letters and the number
of labels.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating

open GI.FiniteAlgebra GI.Abelian.Letters Module Equiv

variable {F Ω V : Type} [Field F] [Fintype Ω] [DecidableEq Ω] [AddCommGroup V]
  [Module F V] (ρ : ProjectiveRight F (alternatingGroup Ω) V)

def relabel {n : ℕ} (e : Fin n ≃ Ω) : Alt (degree n) →* alternatingGroup Ω where
  toFun g := e.altCongrHom (g ())
  map_one' := map_one _
  map_mul' _ _ := map_mul _ _ _

theorem short [Module.Finite F V] [Nontrivial V] (hn : 6 ≤ Nat.card Ω) :
    ∃ B : Finset Ω, (B.card = Nat.card Ω ∨ B.card + 5 ≤ Nat.card Ω) ∧
      2^B.card * (Nat.card Ω).choose B.card ≤ (finrank F V)^32 ∧
      ∃ φ : Dual F V, φ ≠ 0 ∧ Line ρ (unused B) φ := by
  let n := Nat.card Ω
  let e := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := Ω)).symm).symm
  let σ := ρ.comap (relabel e)
  obtain ⟨B,hb,hcost,φ,hφ,hfix⟩ := retain hn (dualLift σ)
  refine ⟨B.map e.toEmbedding,by rwa [Finset.card_map],?_,φ,hφ,?_⟩
  · rw [Finset.card_map]
    rwa [Subspace.dual_finrank_eq] at hcost
  intro g hg
  obtain ⟨a,rfl⟩ := e.altCongrHom.surjective g
  let u : Alt (degree n) := fun _ => a
  have ha := (mem_unused B a).mp ((unused_map B e a).mp hg)
  obtain ⟨x,hx,hv⟩ := hfix u ha
  obtain ⟨c,hc⟩ := lift_factor σ x
  refine ⟨c,fun v => ?_⟩
  change φ (σ.act u v) = _
  rw [← hx,hc,hv]

end GI.Vector.Coordinates.Alternating
