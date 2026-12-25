module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Lifts

@[expose] public section

/-!
# Conjugation and point transport on a visible frame

The conjugation matrix is formed from the given action and its
inverse on the same ordered permutations. No coordinates on the
endomorphism space other than the grid of rank-one maps are needed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra Module
open GI.FiniteAlgebra.Dispatch (Rows constraint onto requirements lift windowRows)

namespace EndSpace

variable {α : Type} {Γ : Formula.Context α}
    {F : α → Solvable.Frame} (h : Solvable.Data Γ F)

def ambient (B : Solvable.Frame) : Solvable.Frame :=
  let _ : Finite (Space B) := Module.finite_of_finite (ZMod B.p)
  let N := B.N.changeVia B.N.action.onEnd (coords B)
    (B.N.action.factors_solvable B.N.solvable _ B.N.action.factors_onEnd)
  { B with N := N }

include h

theorem action (g : ∀ i, (F i).N.G)
    (hg : Scan.Table Γ (fun i => (F i).act (g i))) :
    Word Γ (fun i => op (F i) ((F i).N.action.act (g i))) :=
  Operators.Full.pack (p := fun i => (F i).p) (V := fun i => (F i).N.V)
    (fun i => (F i).N.coords) (fun i => (F i).N.action.act (g i))
    h.width (Solvable.evaluates.images h g hg)

theorem conjugate (g : ∀ i, (F i).N.G)
    (hg : Scan.Table Γ (fun i => (F i).act (g i)))
    (T : ∀ i, Space (F i)) (ht : Word Γ (fun i => op (F i) (T i))) :
    Word Γ (fun i => op (F i) ((F i).N.action.onEnd.act (g i) (T i))) := by
  have hi : Scan.Table Γ (fun i => (F i).act (g i)⁻¹) :=
    Word.congr (hg.inv h.degree) (fun i => congrArg (Codec.permutation _).put
      (map_inv (F i).act (g i)).symm)
  exact mul h (fun i => (F i).N.action.act (g i))
    (fun i => T i * (F i).N.action.act (g i)⁻¹)
    (action h g hg) (mul h T _ ht (action h (fun i => (g i)⁻¹) hi))

theorem images (g : ∀ i, (F i).N.G)
    (hg : Scan.Table Γ (fun i => (F i).act (g i))) :
    Word Γ (fun i => ops (F i) ((ambient (F i)).images (g i))) := by
  let l := fun i => (coords (F i)).gens
  let n := fun i => (l i).length
  have hw := conjugate (h.liftFin n) (fun z => g z.1) (hg.liftFin n)
    (fun z => (l z.1).get z.2)
    (Elimination.all_rows (p := fun i => (F i).p) (V := fun i => Space (F i))
      (cs := fun i => (coords (F i)).tests) (xs := l) (width h) (generators h))
  exact Elimination.map_rows (l := l) (cs := fun i => (coords (F i)).tests)
    (fun i => (F i).N.action.onEnd.act (g i)) (Elimination.count (generators h)) hw

theorem visible : Solvable.Data Γ (fun i => ambient (F i)) := by
  let k := fun i => (F i).N.gens.length
  let A := fun i => ambient (F i)
  refine ⟨h.prime,h.degree,width h,h.gens,generators h,?_⟩
  exact Affine.collect Codec.nat.list.list (fun i => (F i).N.gens)
    (fun i g => ((A i).images g).map (A i).values) h.count
    (images (h.liftFin k) (fun z => (F z.1).N.gens.get z.2)
      ((h.liftFin k).generatorAt Sigma.snd (Num.finIndex Γ k)))

end EndSpace

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
