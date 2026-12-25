module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Goals
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Generator
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Diagonal

@[expose] public section

/-!
# A radical fiber as one list of left ideals

For a field-fixing movement the original correction identifies each
source ideal with the next one by right multiplication. Appending the
displayed target offset shifts the latter ideal. All children must
admit the same replacement multiplier. The inner unit justifying the
identification never occurs in the input to the comparison.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.FiniteAlgebra GI.Position.Batches
open Ideals Aggregate Module SmallRoot

section Ratio

variable {F C : Type} [Field F] [Ring C] [Algebra F C] [Finite C]

private theorem ratio_iff (U V : Ideal C) (a b : Cˣ)
    (hb : ∀ x, x ∈ U ↔ x * b.val ∈ V) :
    (a * b⁻¹).val ∈ idealizer (F := F) U ↔ ∀ x, x ∈ U ↔ x * a.val ∈ V := by
  have s : stable .left (U.restrictScalars F) := fun _ h t => U.mul_mem_left t h
  have m := (IdealRows.inner_iff (F := F) U V b).mpr hb
  rw [← IdealRows.inner_iff (F := F) U V a]
  exact ⟨fun h => Maps.change (e := AlgEquiv.refl) s m h,
    fun h => Maps.ratio (e := AlgEquiv.refl) s h m⟩

end Ratio

section Transport

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) {i : I} {z w : Z} {g : G}

def rowIdeal (p : c z = i) : Ideal (C i) :=
  IdealRows.transported (eqAlg (F := F) p) (IdealRows.source D z)

theorem rowIdeal_mem (p : c z = i) (x : C i) :
    x ∈ rowIdeal D p ↔ eqAlg (F := F) p.symm x ∈ IdealRows.source D z := by
  subst i
  rfl

theorem rowIdeal_preserves (p : c z = i) (x : C i) :
    eqAlg (F := F) p.symm x ∈ radicalAlgebra (D.K z) ↔
      x ∈ idealizer (F := F) (rowIdeal D p) := by
  subst i
  rfl

theorem carry_source (e : σ.act z g = w) (x : C (c w)) :
    x ∈ IdealRows.source D w ↔ Arrows.carry D e x ∈ IdealRows.source D z := by
  subst w
  exact IdealRows.source_maps D z g x

theorem along_source (p : c z = i) (q : c w = i) (e : σ.act z g = w) :
    Maps ((rowIdeal D p).restrictScalars F) ((rowIdeal D q).restrictScalars F)
      (along D p q e) := by
  intro x
  change x ∈ rowIdeal D q ↔ along D p q e x ∈ rowIdeal D p
  rw [rowIdeal_mem, rowIdeal_mem, carry_source D e]
  change _ ↔ eqAlg (F := F) p.symm
    (eqAlg (F := F) p (Arrows.carry D e (eqAlg (F := F) q.symm x))) ∈ _
  rw [eqAlg_symm_apply]

theorem along_match (p : c z = i) (q : c w = i) (e : σ.act z g = w)
    (h : ρ.act i g = i) {u : (C i)ˣ} (hu : M.pull h = inner F u) (τ : G) :
    ∀ x, x ∈ rowIdeal D p ↔ x * (conjugator D p g u * offset D q τ).val ∈
      IdealRows.shift (rowIdeal D q) (offset D q τ) := by
  have m := along_source D p q e
  have a : along D p q e = inner F (conjugator D p g u) :=
    AlgEquiv.ext (along_apply D p q e h hu)
  rw [a] at m
  intro x
  rw [Units.val_mul, ← mul_assoc, IdealRows.shifted]
  exact (IdealRows.inner_iff (F := F) _ _ _).mp m x

end Transport

namespace Fiber

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}
    (T : Fiber A i N k)

def radicalFrom (j : Fin k) : Ideal (Corner i) := rowIdeal A.rules (T.center j)

def radicalTo (τ : G) (j : Fin k) : Ideal (Corner i) :=
  IdealRows.shift (T.radicalFrom j) (offset A.rules (T.center j) τ)

theorem radical_iff [Finite F] [∀ c : (vertex P R d).Center, IsSimpleRing (Corner c)]
    (τ : G) (fix : N ≤ fieldStab (vertex P R d).motion i)
    (nonzero : Ring.jacobson (A.rules.K A.first) ≠ ⊥)
    (proper : ∀ z, radicalAlgebra (A.rules.K z) ≠ ⊤) (g : N) :
    g ∈ T.goals (.radical (s := s) nonzero proper) τ ↔
      IdealTest.Matches T.action T.radicalFrom (T.radicalTo τ) g := by
  have hf := fix g.property
  have h : (vertex P R d).labels.act i g.val = i := hf.1
  obtain ⟨u, hu⟩ := IdealRows.field_inner (vertex P R d).motion hf h
  rw [T.goals_iff _ τ g h hu]
  refine exists_congr fun a => forall_congr' fun j => ?_
  exact (rowIdeal_preserves A.rules (T.center j) _).trans
    (ratio_iff _ _ a _ (along_match A.rules (T.center j)
      (T.center (T.action.act j g)) (T.move j g).symm h hu τ))

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
