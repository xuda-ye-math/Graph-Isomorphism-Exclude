module

public import GIReduce.Algebra.Finite.FixedRows

@[expose] public section

/-!
# Row-space equality, intersection, addition and linear transport

Orbits keep a row list per point. Equality reduces both lists modulo one
another. The quotient expresses independence of row representatives in the
proofs. No enumeration of all vectors or all subspaces is required.
-/

namespace GI.FiniteAlgebra.Transport

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem rowSpan_append (rs ts : List V) :
    rowSpan K (rs ++ ts) = rowSpan K rs ⊔ rowSpan K ts := by
  rw [rowSpan, rowSpan, rowSpan, ← Submodule.span_union]
  congr 1
  ext z
  simp

def rowEquivalence (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Setoid (List V) :=
  Setoid.ker (rowSpan K)

def RowSpace (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  Quotient (rowEquivalence K V)

namespace RowSpace

def ofRows (K : Type*) [Field K] [Module K V] (rs : List V) : RowSpace K V :=
  Quotient.mk (rowEquivalence K V) rs

def span : RowSpace K V → Submodule K V :=
  Quotient.lift (rowSpan K) (fun _ _ h => h)

theorem ofRows_eq (rs ts : List V) : ofRows K rs = ofRows K ts ↔ rowSpan K rs = rowSpan K ts :=
  Quotient.eq

@[simp] theorem span_ofRows (rs : List V) : span (ofRows K rs) = rowSpan K rs := rfl

theorem span_injective : Function.Injective (span (K := K) (V := V)) :=
  fun x y => Quotient.inductionOn₂ x y (fun _ _ => (ofRows_eq _ _).mpr)

variable {G : Type*} [Group G] (ρ : LinearRight K G V)

def translate (g : G) : RowSpace K V → RowSpace K V :=
  Quotient.map (fun rs => rs.map (ρ.act g)) (by
    intro rs ts h
    change rowSpan K rs = rowSpan K ts at h
    change rowSpan K (rs.map (ρ.act g)) = rowSpan K (ts.map (ρ.act g))
    rw [rowSpan_map, rowSpan_map, h])

theorem translate_span (x : RowSpace K V) (g : G) :
    span (translate ρ g x) = ρ.subspaces.act (span x) g :=
  Quotient.inductionOn x (fun rs => rowSpan_map _ rs)

def action : RightAction G (RowSpace K V) where
  act x g := translate ρ g x
  act_one x := span_injective ((translate_span ρ x 1).trans (ρ.subspaces.act_one _))
  act_mul x g h := by
    apply span_injective
    rw [translate_span, translate_span, translate_span, RightAction.act_mul]

variable [DecidableEq K] (a : Coordinates K V)

def intersect (rs ts : List V) :=
  kernelRows rs (a.tests.map fun (c : V →ₗ[K] K) => ⇑(c.comp (reduceRows ts a.tests)))

theorem intersect_length (rs ts : List V) : (intersect a rs ts).length = rs.length :=
  kernelRows_length _ _

theorem intersect_span (rs ts : List V) :
    rowSpan K (intersect a rs ts) = rowSpan K rs ⊓ rowSpan K ts := by
  let fs := a.tests.map fun (c : V →ₗ[K] K) => ⇑(c.comp (reduceRows ts a.tests))
  have h (f : V → K) (hf : f ∈ fs) : LinearOnSpace ⊤ f := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  ext z
  rw [intersect, kernelRows_correct h le_top, Submodule.mem_inf, ← reduceRows_iff a ts]
  apply and_congr_right'
  constructor
  · exact fun hz => a.separates _ fun c hc => hz _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  · intro hz f hf
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf
    exact (congrArg c hz).trans (map_zero c)

variable [DecidableEq V]

def contained (rs ts : List V) : Bool :=
  let f := reduceRows ts a.tests
  rs.all fun v => decide (f v = 0)

theorem contained_correct (rs ts : List V) :
    contained a rs ts = true ↔ rowSpan K rs ≤ rowSpan K ts := by
  simp only [contained, List.all_eq_true, decide_eq_true_eq, reduceRows_iff a ts]
  symm
  exact Submodule.span_le

def equality : DecidableEq (RowSpace K V) :=
  fun x y => Quotient.recOnSubsingleton₂ x y (fun rs ts =>
    decidable_of_iff ((contained a rs ts && contained a ts rs) = true)
      (by rw [Bool.and_eq_true, contained_correct, contained_correct, ← le_antisymm_iff]
          exact (ofRows_eq _ _).symm))

end RowSpace

end GI.FiniteAlgebra.Transport
