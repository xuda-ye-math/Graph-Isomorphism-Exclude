module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Representatives
public import GIReduce.Auxiliary.Radical.Space

@[expose] public section

/-!
# Coordinates on a vector quotient

Use the representatives selected by reduction against the displayed
rows. They determine the ordered quotient basis and the two linear
maps used to evaluate actions on the translation quotient.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Radical

namespace FactorSpace

section

variable {p n : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (b : Basis (Fin n) (ZMod p) M)
    {J : Submodule (ZMod p) M} (l : List M)
    (h : rowSpan (ZMod p) l = J)

abbrev coord := Space.coords b l h
abbrev basis := (Space.basis b l h).2
abbrev sectionMap := Space.sectionOf b l h

theorem representatives (s : List (M ⧸ J)) :
    Elimination.rows (coord b l h).tests s = matrix b (s.map (sectionMap b l h)) := by
  rw [Elimination.rows,matrix,Elimination.rows,List.map_map]
  apply congrArg Codec.nat.list.list.put
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,Elimination.values,coord,Space.coords,List.map_map]
  rfl

theorem generators :
    Elimination.rows (coord b l h).tests (coord b l h).gens =
      Elimination.rows (Elimination.residualTests (axes b) l) (axes b).gens := by
  rw [representatives,Elimination.residual_table]
  change matrix b (((axes b).gens.map _).map _) = _
  rw [List.map_map]
  rfl

theorem indexed :
    columns (basis b l h) b (sectionMap b l h) =
      Elimination.rows (coord b l h).tests
        (echelon (coord b l h).gens (coord b l h).tests) := by
  let c := coord b l h
  let xs := echelon c.gens c.tests
  have hs := echelon_correct c.gens c.tests (fun z _ => c.separates z)
  have eq : ⇑(basis b l h) = xs.get := by
    funext j
    exact rowsBasis_apply xs (hs.1.trans c.spans) hs.2 j
  rw [columns,show (axes (basis b l h)).gens = xs from by
    change (List.finRange xs.length).map (basis b l h) = xs
    rw [eq]
    exact List.map_get_finRange xs,representatives]

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (ZMod (p i)) (M i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (M i)}
    {J : ∀ i, Submodule (ZMod (p i)) (M i)}
    (h : Shown Γ b) (l : ∀ i, List (M i))
    (hl : ∀ i, rowSpan (ZMod (p i)) (l i) = J i)
    (r : Word Γ (fun i => matrix (b i) (l i)))
include h r

theorem generated :
    Word Γ (fun i => Elimination.rows (coord (b i) (l i) (hl i)).tests
      (coord (b i) (l i) (hl i)).gens) :=
  (Elimination.residual (fun i => axes (b i)) (fun i => (axes (b i)).gens) l
    h.prime h.width h.basis r).congr fun i => (generators (b i) (l i) (hl i)).symm

theorem embedding : Map Γ (fun i => basis (b i) (l i) (hl i)) b
    (fun i => sectionMap (b i) (l i) (hl i)) := by
  let c := fun i => coord (b i) (l i) (hl i)
  have m : Num Γ (fun i => (c i).tests.length) :=
    h.width.congr fun _ => (List.length_map _).symm
  have e := Elimination.echelon (fun i => (c i).tests) (fun i => (c i).gens)
    h.prime m (generated h l hl r)
  exact ⟨⟨h.prime,Elimination.count e⟩,h,e.congr fun i => (indexed (b i) (l i) (hl i)).symm⟩

theorem projection : Map Γ b (fun i => basis (b i) (l i) (hl i))
    (fun i => (J i).mkQ) := by
  have a := embedding h l hl r
  refine ⟨h,a.source,?_⟩
  apply a.pullRows (fun i => Function.LeftInverse.injective (g := (J i).mkQ)
    (Space.right (b i) (l i) (hl i)))
    (fun i => (coord (b i) (l i) (hl i)).gens)
  exact (generated h l hl r).congr fun i => representatives (b i) (l i) (hl i) _

end FactorSpace

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
