module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber
public import GIReduce.Auxiliary.Common.State

@[expose] public section

/-!
# A displayed endpoint of a regular history

The two endpoint computations use the same algorithm on mutually
opposite algebras. Each endpoint keeps its original operator bases,
the regular evaluation map and the generator images in order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

structure Port where
  p : ℕ
  [prime : Fact p.Prime]
  V : Type
  [vectors : AddCommGroup V]
  [space : Module (ZMod p) V]
  M : Type
  [ring : Ring M]
  [algebra : Algebra (ZMod p) M]
  G : Type
  [group : Group G]
  A : Side (ZMod p) G V
  R : Regular (ZMod p) V M
  n : ℕ
  t : ℕ
  f : R.Endpoint A n t

namespace Port

attribute [instance] prime vectors space ring algebra group

variable (q : Port)

abbrev F := ZMod q.p
abbrev d := Basis.singleton (Fin 1) q.F
abbrev b := q.f.vector
abbrev c := q.f.common
abbrev op := rowEndBasis q.b
abbrev gens := q.f.gens.map fun g => (q.A.action g).val

instance based : Module.Finite q.F q.V := Module.Finite.of_basis q.b
instance finiteV : Finite q.V := Module.finite_of_finite q.F
instance finiteOp : Finite (RowEnd q.F q.V) := row_finite _ _
instance basedM : Module.Finite q.F q.M := Module.Finite.of_basis q.c
instance finiteM : Finite q.M := Module.finite_of_finite q.F
instance basedE : Module.Finite q.F q.R.E := Module.Finite.of_basis q.f.cross.2

abbrev vec := vector q.c
abbrev rows := matrix q.c
abbrev operators := matrix q.op
abbrev signal := vector q.b

end Port

structure Visible {α : Type} (Γ : Formula.Context α) (q : α → Port) : Prop where
  coeff : Correction Γ (fun i => (q i).b) (fun i => (q i).f.coeff.2)
  source : Correction Γ (fun i => (q i).b) (fun i => (q i).f.source.2)
  cross : Correction Γ (fun i => (q i).b) (fun i => (q i).f.cross.2)
  read : Map Γ (fun i => (q i).c) (fun i => (q i).b) (fun i => (q i).R.read)
  x : Word Γ (fun i => (q i).signal (q i).R.x)
  gens : Word Γ (fun i => (q i).operators (q i).gens)

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Port} (h : Visible Γ q)
include h

theorem weaken {e : β → α} (k : Inclusion Γ Δ e) :
    Visible Δ (fun j => q (e j)) :=
  ⟨h.coeff.weaken k,h.source.weaken k,h.cross.weaken k,h.read.weaken k,
    h.x.weaken k,h.gens.weaken k⟩

theorem reindex (e : β → α) : Visible (Γ.reindex e) (fun j => q (e j)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem liftFin (k : α → ℕ) : Visible (Γ.bindFin k) (fun z => q z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem count : Num Γ (fun i => (q i).f.gens.length) :=
  (Elimination.count h.gens).congr fun _ => List.length_map _

theorem right : Map Γ (fun i => (q i).f.source.2) (fun i => (q i).c)
    (fun i => (q i).R.right.toLinearMap) := by
  refine ⟨h.source.coeff.source,h.read.source,?_⟩
  apply h.read.pullRows (fun i => (q i).R.faithful)
    (fun i => (axes (q i).f.source.2).gens.map (q i).R.right.toLinearMap)
  apply (h.source.cyclic _ h.x).congr
  intro i
  rw [List.map_map]
  apply congrArg (matrix (q i).b)
  apply List.map_congr_left
  intro z _
  exact ((q i).R.at_x z).symm

theorem reverse : Map Γ (fun i => (q i).f.cross.2) (fun i => (q i).c)
    (fun i => (q i).R.reverseMap) := by
  refine ⟨h.cross.coeff.source,h.read.source,?_⟩
  apply h.read.pullRows (fun i => (q i).R.faithful)
    (fun i => (axes (q i).f.cross.2).gens.map (q i).R.reverseMap)
  apply (h.cross.cyclic _ h.x).congr
  intro i
  rw [List.map_map]
  apply congrArg (matrix (q i).b)
  apply List.map_congr_left
  intro z _
  exact ((q i).R.flip.at_x z).symm

theorem common : Nonunit.Visible Γ (fun i => (q i).c) :=
  Map.quotient (fun i => (q i).R.right) (fun i => (q i).R.onto) h.right h.source.visible

end Visible

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
