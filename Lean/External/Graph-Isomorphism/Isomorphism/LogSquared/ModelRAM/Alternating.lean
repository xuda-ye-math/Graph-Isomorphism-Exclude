module

public import Isomorphism.LogSquared.ModelRAM.Gram

@[expose] public section

/-! # Writing the signed block entries of the standard alternating form -/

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
variable {u : α → Format} {n : α → ℕ}

theorem signed_entry {x y : α → ℕ} (s : Supply Γ u) (hn : Num Γ n)
    (hx : Num Γ x) (hy : Num Γ y) :
    Scalar Γ u (fun i => signedEntry (u i) (n i) (x i) (y i)) := by
  apply (Word.iteEq (hx.add hn) hy s.unit
    (Word.iteEq (hy.add hn) hx (s.unit.neg s) s.null)).congr
  intro i
  simp only [signedEntry]
  split_ifs <;> rfl

theorem gram_grid (s : Supply Γ u) (hn : Num Γ n) :
    Grid Γ u (fun i => n i+n i) (fun i => flatGram (u i) (n i)) := by
  let k := fun i => n i+n i
  let j := fun z : Σ i, Fin (k i) => k z.1
  have m := hn.add hn
  apply grid m
  apply line (m.liftFin k)
  have e := signed_entry ((s.lift k).lift j) ((hn.liftFin k).liftFin j)
    ((Num.finIndex Γ k).liftFin j) (Num.finIndex _ j)
  exact e.congr fun _ => (gram_entry ..).symm

def sp (b : Format) (k : ℕ) : Presentation :=
  ⟨StatedSp k b.K,inferInstance,inferInstance,spTable b.table k⟩

def pairEquiv (k : ℕ) : Fin (k+k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm

def symplecticMap (b : Format) (k : ℕ) : RepresentationOf b (k+k) (sp b k) :=
  (generalMap b (pairEquiv k)).inside (StatedSp k b.K) (spTable b.table k)

end GI.LogSquared.Wide.Wire.ModelPlay
end
