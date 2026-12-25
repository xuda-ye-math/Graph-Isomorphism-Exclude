module

public import GIMachine.Quartic.Solvable.Inspect.Visible

@[expose] public section

/-!
# The power kernel and ordered Frobenius-fixed rows

Use the linearity of the prime-field Frobenius to introduce the
equation probes. The original coordinate probes travel through
exactly the same elimination. No change of basis occurs.
-/

namespace GI.RAM.Quartic.Inspect.Visible

open Formula GI.FiniteAlgebra Elimination

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {a : ∀ i, Coordinates (ZMod (p i)) (A i)} (h : Visible Γ a)

include h

theorem nullRows (T : ∀ i, Module.End (ZMod (p i)) (A i))
    (ht : Word (Γ.bindFin fun i => (a i).gens.length)
      (fun z => row (a z.1).tests (T z.1 ((a z.1).gens.get z.2)))) :
    Word Γ (fun i => rows (a i).tests ((a i).nullRows (T i))) := by
  let probes := fun i => (a i).tests.map fun c => c.comp (T i)
  have count : Num Γ (fun i => (probes i).length) :=
    h.width.congr (fun _ => (List.length_map _).symm)
  have seen : Word Γ (fun i => rows (probes i) (a i).gens) := by
    apply (map_rows (l := fun i => (a i).gens) (cs := fun i => (a i).tests)
      (fun i => T i) h.height ht).congr
    intro i
    unfold rows
    rw [List.map_map]
    apply congrArg Codec.nat.list.list.put
    apply List.map_congr_left
    intro x _
    simp only [probes,Function.comp_apply,values,List.map_map,Function.comp_def,
      LinearMap.comp_apply]
  apply (kernel_with probes (fun i => (a i).tests) (fun i => (a i).gens)
    h.prime count h.width seen h.gens).congr
  intro i
  simp only [Coordinates.nullRows,probes,tests,List.map_map,Function.comp_def]
  rfl

theorem nilRows : Word Γ (fun i => rows (a i).tests (Solvable.nilRows (a i))) := by
  let T := fun i => (FiniteField.frobeniusAlgHom (ZMod (p i)) (A i)).toLinearMap
  let N := fun i => (a i).gens.length
  have b := h.liftFin N
  have x := all_rows h.width h.gens
  have pow := b.power (fun z => (a z.1).gens.get z.2) x b.prime
  have eq (i : α) : ⇑(T i) = fun x => x ^ p i := Solvable.power_eq
  apply (h.nullRows T (pow.congr (fun z => by rw [eq]))).congr
  intro i
  rw [Solvable.nilRows,eq]

theorem fixedRows : Word Γ (fun i => rows (a i).tests (Solvable.fixedRows (a i))) := by
  let T := fun i => (FiniteField.frobeniusAlgHom (ZMod (p i)) (A i)).toLinearMap -
    (LinearMap.id : Module.End (ZMod (p i)) (A i))
  let N := fun i => (a i).gens.length
  have b := h.liftFin N
  have x := all_rows h.width h.gens
  have pow := b.power (fun z => (a z.1).gens.get z.2) x b.prime
  have eq (i : α) : ⇑(T i) = fun x => x ^ p i - x := by
    funext x
    rw [show T i = _ from rfl,LinearMap.sub_apply,LinearMap.id_apply,
      AlgHom.toLinearMap_apply,FiniteField.frobeniusAlgHom_apply,ZMod.card]
  have null := h.nullRows T ((sub_row b.prime pow x).congr (fun z => by rw [eq]))
  apply (Elimination.echelon (fun i => (a i).tests) (fun i => (a i).nullRows (T i))
    h.prime h.width null).congr
  intro i
  rw [Solvable.fixedRows,eq]

theorem reduced : Num Γ (fun i => (Solvable.reducedTest (a i)).toNat) := by
  have rank := Elimination.rank (fun i => (a i).tests) (fun i => Solvable.nilRows (a i))
    h.prime h.width h.nilRows
  apply (rank.iteEq (Num.const _ 0) (Num.const _ 1) (Num.const _ 0)).congr
  intro i
  unfold Solvable.reducedTest
  cases GI.FiniteAlgebra.echelon (Solvable.nilRows (a i)) (a i).tests <;> simp

end GI.RAM.Quartic.Inspect.Visible
