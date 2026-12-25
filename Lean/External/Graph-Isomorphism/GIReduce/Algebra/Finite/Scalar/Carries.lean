module

public import GITheory.Algebra.Finite.Scalar.Subspace
public import GIReduce.Algebra.Finite.Scalar.Operators
public import GIReduce.Algebra.Finite.FixedRows

@[expose] public section

/-!
# Computing the scalar transport equations

The rows of the source space are sent through the unknown operator.
Reducing their images modulo the target gives homogeneous linear
equations. In the commuting simple case, a first nonzero solution can
be inverted by solving one more linear system.
-/

namespace GI.FiniteAlgebra

open Module
open scoped IsMulCommutative

variable {F G V : Type*} [Field F] [DecidableEq F] [Group G] [AddCommGroup V] [Module F V]

def Coordinates.decEq (a : Coordinates F V) : DecidableEq V :=
  fun x y => decidable_of_iff (a.tests.all (fun c => decide (c x = c y)) = true) (by
    rw [List.all_eq_true]
    refine ⟨fun h => sub_eq_zero.mp (a.separates _ (fun c hc => ?_)),?_⟩
    · rw [map_sub,of_decide_eq_true (h c hc),sub_self]
    · rintro rfl c _
      simp)

namespace LinearRight

variable (ρ : LinearRight F G V) (a : Coordinates F V) (d : Coordinates F ρ.operators)
  (rs ts : List V)

def carryTests : List (ρ.operators → F) :=
  (rs ×ˢ a.tests).map fun (p : V × (V →ₗ[F] F)) =>
    ⇑(p.2.comp ((reduceRows ts a.tests).comp (ρ.evaluate p.1)))

def carryRows : List ρ.operators := kernelRows d.gens (ρ.carryTests a rs ts)

theorem carryTests_length : (ρ.carryTests a rs ts).length = rs.length * a.tests.length := by
  simp [carryTests,List.length_product]

theorem carryRows_length : (ρ.carryRows a d rs ts).length = d.gens.length :=
  kernelRows_length _ _

theorem carryRows_exact :
    rowSpan F (ρ.carryRows a d rs ts) = ρ.carries (rowSpan F rs) (rowSpan F ts) := by
  have h (f : ρ.operators → F) (hf : f ∈ ρ.carryTests a rs ts) : LinearOnSpace ⊤ f := by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  ext T
  rw [carryRows, kernelRows_correct h le_top, d.spans, and_iff_right Submodule.mem_top,
    ρ.mem_carries,Submodule.map_le_iff_le_comap,rowSpan,Submodule.span_le]
  constructor
  · intro he x hx
    apply (Transport.reduceRows_iff a ts _).mp
    apply a.separates
    intro c hc
    exact he _ (List.mem_map.mpr ⟨(x,c),List.mem_product.mpr ⟨hx,hc⟩,rfl⟩)
  · intro he f hf
    obtain ⟨⟨x,c⟩,hp,rfl⟩ := List.mem_map.mp hf
    exact (congrArg c ((Transport.reduceRows_iff a ts _).mpr
      (he (List.mem_product.mp hp).1))).trans (map_zero c)

def powerIndex (q : ℕ) : ℕ :=
  q ^ (echelon (ρ.carryRows a d rs rs) d.tests).length - 1

theorem powerIndex_exact [Finite F] [Finite V] [Scalar ρ] (q : ℕ) (hq : Nat.card F = q) :
    ρ.powerIndex a d rs q = Nat.card (ρ.carries (rowSpan F rs) (rowSpan F rs)) - 1 := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite (ρ.carries (rowSpan F rs) (rowSpan F rs))
  rw [powerIndex,d.echelon_dimension,ρ.carryRows_exact,← hq,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := F)
      (V := ρ.carries (rowSpan F rs) (rowSpan F rs))]

variable [Finite V] [Scalar ρ]

def makeUnit (b : ρ.operators) (hb : b ≠ 0) : ρ.operatorsˣ :=
  let T := LinearMap.mulLeft F b
  let u := (d.solve d T 1).getD 0
  have he : b * u = 1 :=
    d.solve_getD d T 1 ((Finite.isField_of_domain ρ.operators).mul_inv_cancel hb)
  ⟨b,u,he,(mul_comm u b).trans he⟩

variable [DecidableEq ρ.operators]

def pickUnit (xs : List ρ.operators) : Option ρ.operatorsˣ :=
  match h : xs.find? (fun x => decide (x ≠ 0)) with
  | none => none
  | some b => some (ρ.makeUnit d b (of_decide_eq_true (List.find?_some (p := fun x => decide (x ≠ 0)) h)))

theorem pickUnit_none (xs : List ρ.operators) (h : ρ.pickUnit d xs = none) :
    rowSpan F xs = ⊥ := by
  unfold pickUnit at h
  split at h
  next hn =>
    apply bot_unique
    apply Submodule.span_le.mpr
    intro b hb
    exact of_not_not fun hne => List.find?_eq_none.mp hn b hb (decide_eq_true hne)
  next => contradiction

theorem pickUnit_some (xs : List ρ.operators) {b : ρ.operatorsˣ}
    (h : ρ.pickUnit d xs = some b) : b.val ∈ rowSpan F xs := by
  unfold pickUnit at h
  split at h
  next => contradiction
  next he =>
    cases h
    exact row_mem (List.mem_of_find?_eq_some he)

end LinearRight
end GI.FiniteAlgebra
