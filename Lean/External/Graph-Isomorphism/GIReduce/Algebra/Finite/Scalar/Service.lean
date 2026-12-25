module

public import GIReduce.Algebra.Finite.Scalar.Carries
public import GIReduce.Algebra.Finite.Multiplicative

@[expose] public section

/-!
# Commuting irreducible subspace transport from generators

One row-rank comparison handles unequal dimensions. Otherwise the
procedure computes the operator algebra, a carrying operator and the
order of the scalar stabilizer. It makes at most one multiplicative
preimage calculation on the original permutation domain.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module Transport
open scoped IsMulCommutative

variable {F G V P : Type*} [Field F] [DecidableEq F] [Group G] [DecidableEq G]
  [AddCommGroup V] [Module F V] [Finite V] [Fintype P] [DecidableEq P]
  (ρ : LinearRight F G V) [ρ.Scalar] (π : RightAction G P)
  (xs : List P) (s : List G) (hs : listGroup s = ⊤)
  (a : Coordinates F V) (d : Coordinates F ρ.operators)

section Pull

variable [DecidableEq ρ.operators]

def pullPower (b : ρ.operatorsˣ) (m : ℕ) : Option (GeneratorCoset G) :=
  multiplicative π xs (s.map fun g => (g,ρ.character g ^ m)) (b ^ m)

include hs in
omit [DecidableEq F] in
theorem pullPower_exact (hπ : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs)
    (b : ρ.operatorsˣ) (m : ℕ) :
    answers (ρ.pullPower π xs s b m) = {g | ρ.character g ^ m = b ^ m} := by
  apply multiplicative_correct _ _ _ _ hπ hx ((powMonoidHom m).comp ρ.character)
  · intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl
  · simpa [Function.comp_def] using hs

variable (rs ts : List V) (q : ℕ)

def scalarRows : Option (GeneratorCoset G) :=
  if (echelon rs a.tests).length = (echelon ts a.tests).length then
    match ρ.pickUnit d (ρ.carryRows a d rs ts) with
    | none => none
    | some b => ρ.pullPower π xs s b (ρ.powerIndex a d rs q)
  else none

include hs in
theorem scalarRows_exact [Finite F] (hπ : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs)
    (hq : Nat.card F = q) :
    answers (ρ.scalarRows π xs s a d rs ts q) =
      {g | (rowSpan F rs).map (ρ.act g) = rowSpan F ts} := by
  rw [scalarRows,a.echelon_dimension,a.echelon_dimension]
  split
  next hd =>
    cases hb : ρ.pickUnit d (ρ.carryRows a d rs ts) with
    | none =>
      have he := ρ.pickUnit_none d _ hb
      rw [ρ.carryRows_exact] at he
      ext g
      refine iff_of_false (fun h => h) (fun h => ?_)
      have hm := (ρ.carries_iff _ _ hd (ρ.character g)).mpr h
      rw [he] at hm
      exact (ρ.character g).ne_zero hm
    | some b =>
      have hm := ρ.pickUnit_some d _ hb
      rw [ρ.carryRows_exact] at hm
      rw [ρ.pullPower_exact π xs s hs hπ hx,ρ.powerIndex_exact a d rs q hq]
      ext g
      exact (ρ.scalar_iff _ _ hd b hm g).symm
  next hd =>
    ext g
    refine iff_of_false (fun h => h) (fun h => hd ?_)
    change (rowSpan F rs).map (ρ.act g) = rowSpan F ts at h
    rw [← h,ρ.map_dimension]

end Pull

def scalarTransport (rs ts : List V) (q : ℕ) : Option (GeneratorCoset G) :=
  let d := ρ.opCoordinates s a hs
  let _ := d.decEq
  ρ.scalarRows π xs s a d rs ts q

theorem scalarTransport_exact [Finite F] (rs ts : List V) (q : ℕ)
    (hπ : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs) (hq : Nat.card F = q) :
    answers (ρ.scalarTransport π xs s hs a rs ts q) =
      {g | ρ.subspaces.act (rowSpan F rs) g = rowSpan F ts} :=
  let d := ρ.opCoordinates s a hs
  let _ := d.decEq
  ρ.scalarRows_exact π xs s hs a d rs ts q hπ hx hq

end GI.FiniteAlgebra.LinearRight
