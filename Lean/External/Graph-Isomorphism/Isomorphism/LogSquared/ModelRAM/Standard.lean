module

public import Isomorphism.LogSquared.ModelRAM.Close

@[expose] public section

/-! # Linear tables in the standard finite basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open Matrix
open scoped MatrixGroups
open _root_.CFSG.Open
variable {u : α → Format} {m q : α → ℕ}

def standard (b : Format) (k : ℕ) : Presentation :=
  gl b (Equiv.refl (Fin k))

def standardMap (b : Format) (k : ℕ) : RepresentationOf b k (standard b k) where
  matrix := Units.coeHom (Matrix (Fin k) (Fin k) b.K)
  inj := fun _ _ h => Units.ext h

theorem Space.standardTable (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    CoordinateTable Γ u m (fun i => standard (u i) (m i))
      (fun i => standardMap (u i) (m i)) := by
  refine ⟨s,?_⟩
  apply Archive.Records.congr (s.general pos (fun i => Equiv.refl (Fin (m i))))
  intro i
  apply List.map_congr_left
  intro g _
  simp only [unlabel,Matrix.reindex_symm,Equiv.refl_symm,Matrix.reindex_refl_refl]
  rfl

def su (b : Format) (k q : ℕ) : Presentation :=
  ⟨StatedSU k q b.K,inferInstance,inferInstance,suTable b.table k q⟩

def unitaryMap (b : Format) (k q : ℕ) : RepresentationOf b k (su b k q) :=
  (standardMap b k).inside (StatedSU k q b.K) (suTable b.table k q)

end GI.LogSquared.Wide.Wire.ModelPlay
end
