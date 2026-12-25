module

public import Isomorphism.LogSquared.LightRAM.UnitBasis

@[expose] public section

/-! # Pack the coefficient operators in vector-major order -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches.Context.PrimeSpan
open GI.Position.Batches.Context (coeffAction)
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

namespace Visible
variable (h : Visible aux Γ x)
include h

theorem primeEntries :
    let c := fun i => (x i).native
    let a := fun i => Coordinates.fromBasis (x i).coeffBasis
    let m := fun i => (a i).gens.length
    let n := fun i => (c i).gens.length
    Word ((Γ.bindFin m).bindFin fun z => n z.1) (fun z =>
      Elimination.row (c z.1.1).tests ((x z.1.1).coeffRep
        ((a z.1.1).gens.get z.1.2) ((c z.1.1).gens.get z.2))) := by
  intro c a m n
  let d := fun z : Σ i, Fin (m i) => n z.1
  let Δ := (Γ.bindFin m).bindFin d
  have r (i : α) : m i = (x i).N.m * (x i).B.k := by simp [m,a,Coordinates.fromBasis]
  have s (i : α) : n i = (x i).N.n * (x i).B.k := by simp [n,c,Job.native,Coordinates.fromBasis]
  have u := h.pull (Δ := Δ) (fun z => z.1.1) (some ∘ some) (fun _ _ => rfl)
  have v := u.expandedAxis (fun z => Fin.cast (s z.1.1) z.2) (Num.finIndex (Γ.bindFin m) d)
  apply (u.primeColumn (fun z => Fin.cast (r z.1.1) z.1.2)
    ((Num.finIndex Γ m).liftFin d) _ v).congr
  intro z
  dsimp only [a,c,Job.native]
  rw [Pure.atGen _ _ (r z.1.1),Pure.atGen _ _ (s z.1.1)]
  rfl

theorem primeMatrices [∀ i, FiniteDimensional (ZMod (x i).B.p) (x i).N.V] :
    Word Γ (fun i => Elimination.rows (x i).native.endomorphisms.tests
      ((Coordinates.fromBasis (x i).coeffBasis).gens.map (x i).coeffRep)) := by
  let c := fun i => (x i).native
  let a := fun i => Coordinates.fromBasis (x i).coeffBasis
  let m := fun i => (a i).gens.length
  let n := fun i => (c i).gens.length
  have hm := h.data.m.mul h.field.size
  have hn := h.data.n.mul h.field.size
  have h₁ := Nonunit.basis_width (fun i => tower (x i).B.e (x i).N.b) hn
  have countM : Num Γ m := hm.congr fun _ => by
    simp only [m,a,Coordinates.fromBasis,List.length_map,List.length_finRange]
  have countN : Num Γ n := hn.congr fun _ => by
    simp only [n,c,Job.native,Coordinates.fromBasis,List.length_map,List.length_finRange]
  refine Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => End (ZMod (x i).B.p) (x i).N.V)
    (l := fun i => (a i).gens)
    (cs := fun i => (c i).endomorphisms.tests) (fun i => ⇑(x i).coeffRep) countM ?_
  let T := fun z : Σ i, Fin (m i) => (x z.1).coeffRep ((a z.1).gens.get z.2)
  refine Operators.Full.pack (Γ := Γ.bindFin m) (p := fun z : Σ i, Fin (m i) => (x z.1).B.p)
    (V := fun z => (x z.1).N.V) (fun z => c z.1) T (h₁.liftFin m) ?_
  refine Elimination.map_rows (Γ := Γ.bindFin m) (p := fun z : Σ i, Fin (m i) => (x z.1).B.p)
    (V := fun z => (x z.1).N.V) (l := fun z => (c z.1).gens)
    (cs := fun z => (c z.1).tests) (fun z => ⇑(T z)) (countN.liftFin m) ?_
  exact h.primeEntries

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
