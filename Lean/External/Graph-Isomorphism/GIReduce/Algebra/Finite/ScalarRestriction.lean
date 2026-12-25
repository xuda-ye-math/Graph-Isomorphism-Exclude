module

public import GIReduce.Algebra.Finite.PTransport

@[expose] public section

/-!
# Restriction of scalars for flag transport

Expanding each row by a spanning list of field elements preserves the
underlying set of vectors. Scalar probes compose with the original tests
to yield coordinates for the restricted action. The construction is also
valid with redundant lists on either side of the tower.
-/

namespace GI.FiniteAlgebra.Transport

variable {F K G V : Type*} [Field F] [Field K] [Algebra F K] [Group G]
  [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V]

def expandRows (cs : List K) (rs : List V) : List V :=
  rs.flatMap fun v => cs.map fun c => c • v

omit [Field F] [Algebra F K] [Module F V] [IsScalarTower F K V] in
theorem expandRows_length (cs : List K) (rs : List V) :
    (expandRows cs rs).length = rs.length * cs.length := by
  rw [expandRows, List.length_flatMap]
  simp

theorem expandRows_span (b : Coordinates F K) (rs : List V) :
    rowSpan F (expandRows b.gens rs) = (rowSpan K rs).restrictScalars F := by
  let W := rowSpan F (expandRows b.gens rs)
  have hx (x : V) (h : x ∈ rowSpan K rs) : ∀ k : K, k • x ∈ W := by
    induction h using Submodule.span_induction with
    | mem v hv =>
      let T : K →ₗ[F] V := (LinearMap.id : K →ₗ[F] K).smulRight v
      have hle : rowSpan F b.gens ≤ W.comap T := by
        apply Submodule.span_le.mpr
        intro c hc
        exact row_mem (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨c,hc,rfl⟩⟩)
      rw [b.spans] at hle
      exact fun k => hle (Submodule.mem_top (x := k))
    | zero => intro k; rw [smul_zero]; exact W.zero_mem
    | add x y _ _ hi hj => intro k; rw [smul_add]; exact W.add_mem (hi k) (hj k)
    | smul k v _ ih => intro c; rw [← mul_smul]; exact ih _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    exact (rowSpan K rs).smul_mem c (row_mem hv)
  · intro z hz
    simpa only [one_smul] using hx z hz 1

def expanded (b : Coordinates F K) (a : Coordinates K V) : Coordinates F V where
  gens := expandRows b.gens a.gens
  tests := a.tests.flatMap fun c => b.tests.map fun (t : K →ₗ[F] F) =>
    t.comp (c.restrictScalars F)
  spans := by rw [expandRows_span, a.spans]; rfl
  separates x h := a.separates x fun c hc => b.separates (c x) fun t ht =>
    h _ (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨t,ht,rfl⟩⟩)

theorem expanded_lengths (b : Coordinates F K) (a : Coordinates K V) :
    (expanded b a).gens.length = a.gens.length * b.gens.length ∧
    (expanded b a).tests.length = a.tests.length * b.tests.length := by
  refine ⟨expandRows_length _ _,?_⟩
  simp [expanded, List.length_flatMap]

def restrict (F : Type*) [Field F] [Algebra F K] [Module F V] [IsScalarTower F K V]
    (ρ : LinearRight K G V) : LinearRight F G V where
  act g := (ρ.act g).restrictScalars F
  act_one := ρ.act_one
  act_mul := ρ.act_mul

theorem expandRows_iff (b : Coordinates F K) (ρ : LinearRight K G V)
    (rs ts : List V) (g : G) :
    (restrict F ρ).subspaces.act (rowSpan F (expandRows b.gens rs)) g =
      rowSpan F (expandRows b.gens ts) ↔
    ρ.subspaces.act (rowSpan K rs) g = rowSpan K ts := by
  rw [expandRows_span, expandRows_span, LinearRight.subspaces_act, LinearRight.subspaces_act]
  change Submodule.map ((ρ.act g).restrictScalars F) _ = _ ↔ _
  rw [← Submodule.restrictScalars_map, (Submodule.restrictScalars_injective F K V).eq_iff]

end GI.FiniteAlgebra.Transport
