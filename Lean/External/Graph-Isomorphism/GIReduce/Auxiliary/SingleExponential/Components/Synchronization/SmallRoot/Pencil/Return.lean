module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Implement
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Descend

@[expose] public section

/-!
# Computing the corrections in the original corner
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module


variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {b i j k : I} {g h : G}
variable {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}
    {L : Place M b α o t}

namespace Place

variable (L : Place M b α o t) (p : Occurrence ρ b t i) (e : ρ.act i g = j) (s : (C b)ˣ)

/-- Read the conjugation at the base as an automorphism of the source corner. -/
def transfer : C i ≃ₐ[F] C i :=
  (((M.pull e).symm.trans (M.pull (L.next p e).atCenter)).trans
    (inner F s)).trans (M.pull p.atCenter).symm

theorem transfer_eq (u : (C i)ˣ) :
    L.transfer p e s = inner F u ↔ Aligned M p.atCenter e (L.next p e).atCenter u s := by
  constructor
  · intro he x
    change M.pull p.atCenter (inner F u (M.pull e x)) = _
    rw [← he,transfer,AlgEquiv.trans_apply,AlgEquiv.trans_apply,AlgEquiv.trans_apply,
      AlgEquiv.symm_apply_apply,AlgEquiv.apply_symm_apply]
  intro hu
  apply AlgEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := (M.pull e).surjective x
  apply (M.pull p.atCenter).injective
  rw [transfer,AlgEquiv.trans_apply,AlgEquiv.trans_apply,AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply,AlgEquiv.apply_symm_apply]
  exact (hu y).symm

variable [Finite F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]

theorem transfer_inner : ∃ u : (C i)ˣ, L.transfer p e s = inner F u := by
  obtain ⟨u,hu⟩ := L.backward p e s
  exact ⟨u,(L.transfer_eq p e s u).mpr hu⟩

variable [DecidableEq F] {n : ℕ} (w : Basis (Fin n) F (C i))

def returned : (C i)ˣ :=
  implement w (L.transfer p e s) (L.transfer_inner p e s)

theorem returned_aligned :
    Aligned M p.atCenter e (L.next p e).atCenter (L.returned p e s w) s :=
  (L.transfer_eq p e s _).mp (implement_spec w _ _)

end Place

variable {K V : Type} [Field K] [Algebra K (C b)] [Algebra F K] [IsScalarTower F K (C b)]
    [AddCommGroup V] [Module K V]
    {P : Anchor (Coefficients.constant (K := K) (G := α.stabilizer o) (C := C b)) V}
    {Q : Question P} {X Y Z : Fin m → V}
variable [Finite F] [DecidableEq F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]
    {J : Type} {σ : RightAction G J} {c : J → I}

/-- Keep one occurrence for each original center. The choice may be
independent of the transition paths prescribed by the chart. -/
def descend (R : Relaxation L.chart Q X Y) (h : Covariant L Q X Y)
    (step : ∀ z g, ρ.act (c z) g = c (σ.act z g))
    (point : ∀ z, Occurrence ρ b t (c z))
    (w : ∀ z, Σ n, Basis (Fin n) F (C (c z))) :
    Descent L Q X Y σ c where
  step := step
  point := point
  U z g := L.returned (point z) (step z g) (R.U (point z).idx g) (w z).2
  V z := L.returned (point z) (ρ.act_one _) (R.V (point z).idx) (w z).2
  source z g := ⟨_,L.returned_aligned _ _ _ _,R.source _ _⟩
  target z := by
    refine ⟨_,L.returned_aligned _ _ _ _,?_⟩
    rw [Place.name,α.act_one,L.chart.one]
    exact R.target _
  stable := h
  proper := R.proper

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
