module

public import GIReduce.Auxiliary.Radical.Powers

@[expose] public section

/-!
# A basis of a quotient of vector spaces by row reduction
-/

noncomputable section

namespace GI.Auxiliary.Radical.Space

open Module GI.FiniteAlgebra GI.Position.Batches

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  [DecidableEq F] {n : ℕ} (b : Basis (Fin n) F V) {U : Submodule F V}
  (xs : List V) (hx : rowSpan F xs = U)

def sectionOf : (V ⧸ U) →ₗ[F] V :=
  let c := Coordinates.fromBasis b
  U.liftQ (reduceRows xs c.tests)
    (hx ▸ reduceRows_zero xs c.tests (fun z _ => c.separates z))

theorem right (x : V ⧸ U) : U.mkQ (sectionOf b xs hx x) = x := by
  obtain ⟨v,rfl⟩ := U.mkQ_surjective x
  symm
  exact (Submodule.Quotient.eq U).mpr (hx.le (sub_reduceRows xs _ v))

def coords : Coordinates F (V ⧸ U) where
  gens := (Coordinates.fromBasis b).gens.map U.mkQ
  tests := (Coordinates.fromBasis b).tests.map fun c => c.comp (sectionOf b xs hx)
  spans := by
    rw [Coordinates.rowSpan_image,Coordinates.spans,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr U.mkQ_surjective
  separates x h := by
    have e : sectionOf b xs hx x = 0 :=
      (Coordinates.fromBasis b).separates _ fun c hc => h _ (List.mem_map_of_mem hc)
    exact (right b xs hx x).symm.trans ((congrArg U.mkQ e).trans (map_zero _))

def basis : IndexedBasis F (V ⧸ U) := GI.Auxiliary.Residue.Computed.indexed (coords b xs hx)

theorem limit : (basis b xs hx).1 ≤ n := by
  apply (GI.Auxiliary.Residue.Computed.size _).trans
  simp [coords,Coordinates.fromBasis]

end GI.Auxiliary.Radical.Space
