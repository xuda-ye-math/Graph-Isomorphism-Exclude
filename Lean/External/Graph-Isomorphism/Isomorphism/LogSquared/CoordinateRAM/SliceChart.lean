module

public import Isomorphism.LogSquared.CoordinateRAM.SliceRun
public import GIReduce.LogSquared.Coordinates.SliceProbes
public import GIMachine.Quartic.Affine.Scalars.Coordinates

@[expose] public section

/-! # An ordered simple-module chart in the algebra input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.Native.Corners
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

variable {E V : α → Type} [∀ i, Field (E i)] [∀ i, Algebra (ZMod (p i)) (E i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (E i) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (E i) (V i))} (h : Nonunit.Visible Γ b)
    [∀ i, FiniteDimensional (E i) (V i)] [∀ i, Nontrivial (V i)]
    (dim : Num Γ (fun i => finrank (E i) (V i)))
    {k : α → ℕ} {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (E i)}
    (M : ScalarSpace Γ c (fun i => Coordinates.fromBasis (b i)))
    (t : ∀ i, (Slice.primitive (Coordinates.fromBasis (b i))).Column)

section
variable {q : ℕ} [Fact q.Prime] {K X : Type} [Field K] [Algebra (ZMod q) K]
  [AddCommGroup X] [Module K X] [Module (ZMod q) X] [IsScalarTower (ZMod q) K X]
  {s : Slice K X} (l : s.Column) (a : Coordinates (ZMod q) (End K X))

theorem measured (x : X) : row (l.probes a).tests x = row a.tests (l.encode x) := by
  simp only [row,values,Slice.Column.probes,List.map_map,Function.comp_def]
  rfl

theorem measuredList (xs : List X) :
    rows (l.probes a).tests xs = rows a.tests (xs.map l.encode) := by
  rw [rows,rows,List.map_map]
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,values,Slice.Column.probes,List.map_map,Function.comp_def]
  rfl

end

include M in
theorem columnSpace :
    ScalarSpace Γ c (fun i => (t i).probes (Coordinates.fromBasis (b i))) := by
  refine ⟨M.field,M.width.congr (fun _ => (List.length_map _).symm),?_⟩
  intro β Δ e inc u x hu hx
  apply (M.act inc u (fun j => (t (e j)).encode (x j)) hu
    (hx.congr fun _ => measured _ _ _)).congr
  intro j
  rw [measured,map_smul]

include h dim M
theorem chart :
    ScalarChart Γ c (fun i => (t i).probes (Coordinates.fromBasis (b i)))
      (fun i => (t i).orderedBasis (Coordinates.fromBasis (b i))) := by
  let d := fun i => Coordinates.fromBasis (b i)
  let m := fun i => (d i).gens.length
  let a := fun i => (Slice.primitive (d i)).proj
  have hv := all_rows (xs := fun i => (d i).gens) (cs := fun i => (d i).tests) h.width h.basis
  have hw := (h.liftFin m).mul (fun z => (d z.1).gens.get z.2) (fun z => a z.1) hv
    ((projection h dim).liftFin m)
  have ht := map_rows (l := fun i => (d i).gens) (cs := fun i => (d i).tests)
    (fun i x => x * a i) h.height hw
  refine ⟨columnSpace M t, (M.select ht).congr ?_⟩
  intro i
  rw [measuredList,Slice.Column.columns]

end GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
end
