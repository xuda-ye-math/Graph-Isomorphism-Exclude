module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Alphabet
public import Isomorphism.LogSquared.ModelRAM.Subgroup

@[expose] public section

/-! # A common column alphabet for all three polar covers -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual Matrix
open scoped MatrixGroups
variable {u : α → Format} {m : α → ℕ}

structure PolarData (b : Format) (k : ℕ) where
  I : Type
  fin : Fintype I
  dec : DecidableEq I
  index : Fin k ≃ I
  K : Subgroup (GL I b.K)
  table : CoverTable K

attribute [instance] PolarData.fin PolarData.dec

namespace PolarData
variable {b : Format} {k : ℕ} (p : PolarData b k)

def group : Presentation := ⟨p.K,inferInstance,inferInstance,p.table⟩
def coords : RepresentationOf b k p.group := (generalMap b p.index).inside p.K p.table
def letters : Alphabet p.group :=
  ⟨p.I → b.K,inferInstance,fun x => packRow b.pack (x ∘ p.index),
    columnList b.table p.index,k,aux (Polar.natural p.K)⟩

theorem fixed (x : p.I → b.K) (g : p.K) :
    (aux (Polar.natural p.K)).act x g = x ↔
      p.coords.matrix g *ᵥ (x ∘ p.index) = x ∘ p.index := by
  rw [aux_fixed]
  change g.val.val *ᵥ x = x ↔
    (g.val.val.submatrix p.index p.index) *ᵥ (x ∘ p.index) = x ∘ p.index
  rw [submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  exact ⟨fun h => congrArg (· ∘ p.index) h,fun h => funext fun i => by
    obtain ⟨j,rfl⟩ := p.index.surjective i
    exact congrFun h j⟩

end PolarData

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
