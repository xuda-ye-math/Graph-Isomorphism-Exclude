module

public import Isomorphism.SingleExponential.Chief.Render.Cell
public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Fourth

@[expose] public section

/-!
# Independent equations at the single-exponential work scale

The ordered scalar, passive and moving blocks are those of the common
independent system. The observations below need only the chart data and
the active route. They do not require an enumeration work allowance.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Independent
open GI.Vector.Coordinates Spectral

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

abbrev Point.equations {d : ℕ} (z : Point d) : Terminal.Point d :=
  ⟨z.hd,z.p,z.P,z.M,z.m,z.u,z.view,z.C,z.main,z.y⟩

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    {w : ∀ i, Route (z i).C.activePerm}

namespace Shown

variable (h : Shown Γ z)
include h

theorem scalarRows : Word Γ (fun i =>
    Elimination.rows (z i).M.coords.endomorphisms.tests (z i).equations.scalarRows) := by
  exact Operators.fromBasisRows (p := fun i => (z i).p)
    (V := fun i => Module.End (ZMod (z i).p) (z i).M.V)
    (n := fun i => (z i).M.coords.endomorphisms.dimension)
    (fun i => (z i).M.coords.endomorphisms) (fun i => (z i).M.coords.endomorphisms.elimBasis)
    h.data.prime h.data.endWidth h.data.endDimension h.data.endBasis
    (fun i => (z i).equations.scalarRows) h.data.commutantImages

theorem passiveRows : Word Γ (fun i =>
    Elimination.rows (z i).M.coords.endomorphisms.tests (z i).equations.passiveRows) := by
  let l := fun i => (z i).C.lineSlots
  let n := fun i => (l i).length
  let j := fun a : Σ i, Fin (n i) => ((l a.1).get a.2).val
  have k := h.layers.liftFin n
  have idx : Num (Γ.bindFin n) (fun a => (j a).val) :=
    k.lineAt (j := Sigma.snd) (Num.finIndex Γ n)
  have rows := k.data.slotRows k.view (fun a => (z a.1).C) j
    (k.survey.level (fun a => (j a).castSucc) idx)
    (k.survey.level (fun a => (j a).succ) (idx.add (Num.const _ 1)))
  exact collectRows (cs := fun i => (z i).M.coords.endomorphisms.tests)
    l (fun i a => (z i).C.slotRows a.val) h.layers.lineLength rows

theorem fixedRows : Word Γ (fun i =>
    Elimination.rows (z i).M.coords.endomorphisms.tests (z i).equations.fixedRows) :=
  Elimination.append_rows h.scalarRows h.passiveRows

end Shown

namespace Shown

variable (h : Shown Γ z) (route : RouteData Γ (fun i => (z i).equations) w)

include h route

theorem activePair (a : ∀ i, (z i).C.activeSlots)
    (ha : Spectral.At Γ (fun i => (z i).C.activeRows) a) :
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      ((z i).C.activeAlgebra ((w i).source (a i)))) ∧
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      (((z i).C.activeAlgebra ((w i).source (a i))).map
        ((z i).M.action.onEnd.act ((w i).letter (a i))))) := by
  obtain ⟨src,move⟩ := route.read a ha
  have left := h.layers.activeAlgebra (fun i => (w i).source (a i)) src
  exact ⟨left,h.data.conjugateRows (fun i => (z i).view.faithful)
    (fun i => (w i).letter (a i)) move _ left⟩

theorem movingRows :
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      ((z i).equations.sourceRows (w i))) ∧
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      ((z i).equations.imageRows (w i))) := by
  let l := fun i => (z i).C.activeRows
  let n := fun i => (l i).length
  let a := fun j : Σ i, Fin (n i) => (l j.1).get j.2
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let e : (Σ i, Fin (n i)) → α := Sigma.fst
  have k := h.pull (Δ := Γ.bindFin n) e inc.port inc.value
  have sub : RouteData (Γ.bindFin n) (fun j => (z j.1).equations) (fun j => w j.1) :=
    RouteData.weaken (z := fun i => (z i).equations) (w := w) route (e := e) inc
  have pair := Shown.activePair (Γ := Γ.bindFin n) (z := fun j => z (e j)) (w := fun j => w (e j)) k sub a
    ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩
  have hn := h.layers.activeLength
  exact ⟨collectRows (cs := fun i => (z i).M.coords.endomorphisms.tests) l
    (fun i x => (z i).C.activeAlgebra ((w i).source x)) hn pair.1,
    collectRows (cs := fun i => (z i).M.coords.endomorphisms.tests) l
      (fun i x => ((z i).C.activeAlgebra ((w i).source x)).map
        ((z i).M.action.onEnd.act ((w i).letter x))) hn pair.2⟩

end Shown

namespace Shown

variable (h : Shown Γ z) (w : ∀ i, Route (z i).C.activePerm) (route : RouteData Γ (fun i => (z i).equations) w)
include h route

theorem independentPairs :
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      (((z i).C.independentPairs (w i)).map Prod.fst)) ∧
    Word Γ (fun i => Elimination.rows (z i).M.coords.endomorphisms.tests
      (((z i).C.independentPairs (w i)).map Prod.snd)) := by
  obtain ⟨src,img⟩ := h.movingRows (w := w) route
  have fixed := h.fixedRows
  exact ⟨(Elimination.append_rows fixed src).congr fun i =>
      congrArg (Elimination.rows (z i).M.coords.endomorphisms.tests) ((z i).equations.input_eq (w i)).symm,
    (Elimination.append_rows fixed img).congr fun i =>
      congrArg (Elimination.rows (z i).M.coords.endomorphisms.tests) ((z i).equations.output_eq (w i)).symm⟩

theorem independentMatrix : Word Γ (fun i =>
    Elimination.row (z i).M.coords.endomorphisms.tests ((z i).C.independentMatrix (w i))) := by
  obtain ⟨left,right⟩ := h.independentPairs w route
  exact h.data.independent (fun i => (z i).C) w left right

theorem independentImages : Word Γ (fun i => Elimination.rows (z i).M.coords.tests
    ((z i).M.coords.gens.map ((z i).C.independentMatrix (w i)))) :=
  h.data.endImages _ (h.independentMatrix w route)

end Shown

namespace Shown

variable (h : Shown Γ z)
include h

theorem nativeOperator (T : ∀ i, Module.End (z i).M.powerBase.K (z i).M.V)
    (ht : Word Γ (fun i => Elimination.row (z i).M.coords.endomorphisms.tests
      ((T i).restrictScalars (ZMod (z i).p)))) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.ambientRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientBasis (T i)) := by
  let C := fun i => (z i).C
  apply Spectral.Table.make (h.data.scalarBasis C) (h.data.ambientLength C)
  intro β Δ e inc r s hr hs
  have k := h.data.pull (Δ := Δ) e inc.port inc.value
  exact (k.nativeChart (fun j => C (e j))).matrix_entry k.basis
    (T := fun j => T (e j)) (ht.weaken inc) (r := r) (s := s) (At.fin hr) (At.fin hs)

theorem fourthOperator (T : ∀ i, Module.End (z i).M.powerBase.K (z i).M.V)
    (ht : Word Γ (fun i => Elimination.row (z i).M.coords.endomorphisms.tests
      ((T i).restrictScalars (ZMod (z i).p)))) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis
        (Frame.FourthPower.fourOp (T i))) := by
  have b := h.data.scalarBasis (fun i => (z i).C)
  have n := h.data.ambientLength (fun i => (z i).C)
  have t := h.nativeOperator T ht
  have q := Spectral.Table.tensor b n n t t
  apply Word.congr (Spectral.Table.tensor b (productLength n n) (productLength n n) q q)
  intro i
  exact congrArg (Spectral.encode (z i).C.scalarBasis (z i).M.fourthRows)
    (Frame.Chief.four_matrix (z i).M.ambientBasis (T i))

theorem fourthEquiv (e : ∀ i, (z i).M.V ≃ₗ[(z i).M.powerBase.K] (z i).M.V)
    (ht : Word Γ (fun i => Elimination.row (z i).M.coords.endomorphisms.tests
      ((e i).toLinearMap.restrictScalars (ZMod (z i).p)))) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis
        (fourth (z i).M.powerBase.K (e i)).toLinearMap) :=
  h.fourthOperator (fun i => (e i).toLinearMap) ht

end Shown

theorem Shown.independentFourth (h : Shown Γ z)
    (w : ∀ i, Route (z i).C.activePerm) (route : RouteData Γ (fun i => (z i).equations) w) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis
        (fourth (z i).M.powerBase.K (((z i).C.independentMatrix_solves (w i)).equiv
          ((z i).C.independentMatrix_nonzero (w i)))).toLinearMap) := by
  let e := fun i => ((z i).C.independentMatrix_solves (w i)).equiv
    ((z i).C.independentMatrix_nonzero (w i))
  exact h.fourthEquiv e (h.independentMatrix w route)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
