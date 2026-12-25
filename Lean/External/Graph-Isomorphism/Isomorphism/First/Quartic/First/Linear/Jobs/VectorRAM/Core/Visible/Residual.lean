module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.OnDemand
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Roots
public import GIReduce.Vector.Homogeneous.Quartic.System.Residual

@[expose] public section

/-!
# Residual generators of an actual cyclic core
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)
open scoped IsMulCommutative

open GI.Vector.Homogeneous.Relative.CoreRows
open Visible.Socle

namespace Residue

variable (q : Jobs.Transport.Query)
    (D E : Subgroup q.A.top.ker) [D.Normal] (h : RelativeCore q.A.top.ker D E)
    (s : List q.N.G) (hs : listGroup s = (D.map q.A.top.ker.subtype).comap q.A.denote)
    (t : List q.N.G) (ht : listGroup t = H q.A E)

def problem : Problem where
  v := (Initial.view q).restrict (H q.A E)
  L := GI.Linear.Core.residual D E
  π := CoreRows.project q.A D E
  onto := CoreRows.surjective q.A
  d := q.d
  bounded := CoreRows.bounded q.A
  s := fullList (H q.A E) t ht
  full := fullList_eq _ _ _
  t := GI.Service.liftList (H q.A E) s (CoreRows.subset q.A h s hs)
  ker := by
    erw [CoreRows.kernel q.A (D := D) (E := E),← hs]
    exact liftList_eq _ _ _
  free := h.radicalFree

theorem source : let p := problem q D E h s hs t ht
    p.s.map p.v.act = t.map (cover q.N) :=
  Atom.Route.visible_full (Initial.view q) (H q.A E) t ht

theorem kernel : let p := problem q D E h s hs t ht
    p.t.map p.v.act = s.map (cover q.N) :=
  let p := problem q D E h s hs t ht
  (List.map_map (l := p.t) (g := cover q.N) (f := (H q.A E).subtype)).symm.trans
    (congrArg (List.map (cover q.N))
      (liftList_map (H q.A E) s (CoreRows.subset q.A h s hs)))

theorem output : let p := problem q D E h s hs t ht
    (GI.Vector.Homogeneous.Split.Atoms.liftedRows p.v.D p.π p.onto p.s p.full
      p.t p.ker p.free p.bounded).map p.v.act =
    (q.A.residualRows h s hs t ht).map (cover q.N) := by
  dsimp only [Relative.residualRows]
  rw [List.map_map]
  rfl

end Residue

namespace Ready

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

theorem residualRows (input : Ready Γ x)
    (D E : ∀ i, Subgroup (x i).A.top.ker) [∀ i, (D i).Normal]
    (h : ∀ i, RelativeCore (x i).A.top.ker (D i) (E i))
    (s : ∀ i, List (x i).N.G)
    (hs : ∀ i, listGroup (s i) = ((D i).map (x i).A.top.ker.subtype).comap (x i).A.denote)
    (t : ∀ i, List (x i).N.G) (ht : ∀ i, listGroup (t i) = H (x i).A (E i))
    (sw : Word Γ (fun i => listWord (x i) (s i)))
    (tw : Word Γ (fun i => listWord (x i) (t i))) :
    Word Γ (fun i => listWord (x i)
      ((x i).A.residualRows (h i) (s i) (hs i) (t i) (ht i))) := by
  let p := fun i => Residue.problem (x i) (D i) (E i) (h i) (s i) (hs i) (t i) (ht i)
  have data : Visible.Socle.Input Γ p := by
    refine ⟨input.data.degree,input.degree,input.scale,input.five,?_,?_⟩
    · exact tw.congr fun i => congrArg (Codec.permutation (x i).n).list.put
        (Residue.source (x i) (D i) (E i) (h i) (s i) (hs i) (t i) (ht i)).symm
    exact sw.congr fun i => congrArg (Codec.permutation (x i).n).list.put
      (Residue.kernel (x i) (D i) (E i) (h i) (s i) (hs i) (t i) (ht i)).symm
  exact Word.congr data.lifted fun i => congrArg (Codec.permutation (x i).n).list.put
    (Residue.output (x i) (D i) (E i) (h i) (s i) (hs i) (t i) (ht i))

end Ready

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core
