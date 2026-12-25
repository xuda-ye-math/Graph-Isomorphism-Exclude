module

public import GIMachine.Quartic.Field.Product
public import GIMachine.Quartic.Elimination.Result
public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Coordinates

@[expose] public section

/-!
# Eliminating redundant tests by transposing the coordinate table

The tests are reduced using the original generating vectors. Any other
list can travel through the same elimination as an auxiliary matrix,
so the selected functionals act on new vectors in the required order.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image

namespace Thin

open GI.FiniteAlgebra GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra.Coordinates (evaluationAt)

variable {α : Type} {Γ : Formula.Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]

local notation "Form" => fun i => V i →ₗ[ZMod (p i)] ZMod (p i)

theorem dual_eq (i : α) (c : List (Form i)) (l : List (V i)) :
    Elimination.rows (l.map evaluationAt) c = Coeff.matrix c l (fun t v => t v) := by
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro t _
  rw [Elimination.values,List.map_map]
  rfl

theorem dual (c : ∀ i, List (Form i)) (l : ∀ i, List (V i))
    (hc : Num Γ (fun i => (c i).length))
    (h : Word Γ (fun i => Elimination.rows (c i) (l i))) :
    Word Γ (fun i => Elimination.rows ((l i).map evaluationAt) (c i)) := by
  have f := Coeff.transpose (cs := l) (ds := c) (p := p)
    (g := fun _ v t => t v) hc h
  exact f.congr fun i => (dual_eq i (c i) (l i)).symm

theorem original (c : ∀ i, List (Form i)) (l : ∀ i, List (V i))
    (hl : Num Γ (fun i => (l i).length))
    (h : Word Γ (fun i => Elimination.rows ((l i).map evaluationAt) (c i))) :
    Word Γ (fun i => Elimination.rows (c i) (l i)) := by
  have f : Word Γ (fun i => Coeff.matrix (c i) (l i) (fun t v => t v)) := by
    exact h.congr fun i => dual_eq i (c i) (l i)
  exact Coeff.transpose hl f

variable (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (hp : Num Γ p) (hn : Num Γ (fun i => (a i).tests.length))
    (ha : Word Γ (fun i => Elimination.rows (a i).tests (a i).gens))

include hp hn ha

theorem reduced (l : ∀ i, List (V i))
    (h : Word Γ (fun i => Elimination.rows (a i).tests (l i))) :
    Word Γ (fun i => Elimination.rows (a i).thin.tests (l i)) := by
  let c := fun i => (a i).tests
  let g := fun i => (a i).gens
  have lg := count ha
  have ll := count h
  have e := Elimination.echelon_with (p := p) (V := Form)
    (fun i => (g i).map evaluationAt) (fun i => (l i).map evaluationAt) c hp
    (lg.congr fun _ => (List.length_map _).symm) (ll.congr fun _ => (List.length_map _).symm)
    (dual c g hn ha) (dual c l hn h)
  exact original (fun i => (a i).thin.tests) l ll e

theorem basis :
    Word Γ (fun i => Elimination.rows (a i).thin.tests (a i).thin.gens) :=
  reduced a hp hn ha (fun i => (a i).thin.gens)
    (Elimination.echelon (fun i => (a i).tests) (fun i => (a i).gens) hp hn ha)

theorem single (v : ∀ i, V i) (h : Word Γ (fun i => row (a i).tests (v i))) :
    Word Γ (fun i => row (a i).thin.tests (v i)) := by
  have e := reduced a hp hn ha (fun i => [v i]) (Elimination.singleton h)
  apply (e.afterFields (Num.const _ 1)).congr
  intro i
  change afterFields (Codec.nat.put 1 ++ (row (a i).thin.tests (v i) ++ [])) 1 = _
  rw [Restrict.after_one,List.append_nil]

end Thin

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
