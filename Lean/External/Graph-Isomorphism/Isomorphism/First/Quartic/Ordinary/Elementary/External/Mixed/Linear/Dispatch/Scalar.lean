module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Unit

@[expose] public section

/-!
# The commuting irreducible subspace leaf

Compare the two ranks and, when equal, pull the selected unit
through the powered character of the original permutation action.
The terminal result is the exact ordered coset before shortening.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra
open Powers (fetch exponent carrying)
open scoped IsMulCommutative

namespace Job

variable (X : Job)

abbrev rank (s : List X.N.V) := (FiniteAlgebra.echelon s X.N.coords.tests).length

def scalar (hs : X.N.action.Scalar) := (X.request.scalar (a := 0) hs).answer

theorem scalar_eq (hs : X.N.action.Scalar) :
    let _ := hs
    X.scalar hs = if X.rank X.request.rs = X.rank X.request.ts then
        fetch X.toFrame (carrying X.toFrame X.request.rs X.request.ts)
          (exponent X.toFrame X.request.rs)
      else none := by
  let _ := hs
  change X.N.action.scalarTransport X.N.π X.N.points X.N.gens X.N.generated
    X.N.coords X.request.rs X.request.ts X.p = _
  simp only [LinearRight.scalarTransport,LinearRight.scalarRows,rank,
    fetch,exponent,LinearRight.powerIndex,carrying,Solvable.Scalar.chart]
  split
  · split
    · rename_i e
      erw [e]
    · rename_i b e
      erw [e]
  · rfl

end Job

variable {α : Type} {Γ : Formula.Context α} {X : α → Job}
    (h : Input Γ X)
include h

theorem Input.rank (s : ∀ i, List (X i).N.V)
    (hs : Word Γ (fun i => (X i).rows (s i))) : Num Γ (fun i => (X i).rank (s i)) :=
  Elimination.rank (fun i => (X i).N.coords.tests) s h.prime h.width hs

theorem Input.scalar (hs : ∀ i, (X i).N.action.Scalar) :
    Word Γ (fun i => Solvable.reply (X i).act ((X i).scalar (hs i))) := by
  let r := fun i => (X i).request.rs
  let s := fun i => (X i).request.ts
  let l := fun i => carrying (X i).toFrame (r i) (s i)
  let _ := hs
  have hq := Powers.fetch_word h.toData l (Powers.carry h.toData r s h.source h.target)
    (Powers.dimension h.toData r h.source)
  apply (Word.iteEq (h.rank r h.source) (h.rank s h.target) hq (Word.bit _ false)).congr
  intro i
  rw [(X i).scalar_eq (hs i)]
  dsimp only [l,r,s]
  split <;> rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
