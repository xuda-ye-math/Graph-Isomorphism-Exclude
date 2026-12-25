module

public import Isomorphism.Quartic.Affine.Induced.Ending
public import GIMachine.Quartic.Affine.Induced.Wire
public import GIMachine.First.Labels.Transform
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Reading the stored vectors and quotient chain from a principal call
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {a i : ℕ}

structure FinalData (Γ : Context α) (z : α → Principal.Final a i) : Prop where
  parent : Data Γ (M := fun t => (z t).M) (fun t => (z t).u) (fun t => (z t).x)
  chain : ChainData Γ (M := fun t => (z t).M) (fun t => (z t).u) (fun t => (z t).C)
  scale : Num Γ (fun t => (z t).N)
  source : Word Γ (fun t => Elimination.row (z t).M.coords.tests (z t).v)
  target : Word Γ (fun t => Elimination.row (z t).M.coords.tests (z t).w)

namespace FinalData

variable {z : α → Principal.Final a i}

theorem read (h : Word Γ (fun t => (z t).input)) : FinalData Γ z := by
  unfold Principal.Final.input Descent.LinearCase.packet at h
  obtain ⟨hr,h⟩ := Fields.split h
  obtain ⟨hv,h⟩ := Fields.split h
  obtain ⟨hw,h⟩ := Fields.split h
  unfold Descent.Problem.input at h
  obtain ⟨hn,hp⟩ := Labels.readNat h
  exact ⟨Data.read hp,ChainData.read hr,hn,hv,hw⟩

end FinalData
end GI.RAM.First.Quartic.Inflation.Affine.Induced
