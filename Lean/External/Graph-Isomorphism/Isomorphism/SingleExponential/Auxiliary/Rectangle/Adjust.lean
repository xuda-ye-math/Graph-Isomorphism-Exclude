module

public import Isomorphism.SingleExponential.Auxiliary.Rectangle.Kernel
public import GIMachine.Auxiliary.SingleExponential.Rectangle.Extension

@[expose] public section

/-!
# The centralizing section at visible permutation labels

The identity test uses the faithful degree. At nonidentity labels we
use precisely the matrix returned by the ordered kernel calculation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Rectangle
open GI.Position.Batches GI.FiniteAlgebra GI.Faithful Module MulOpposite

open Formula First First.Image GI.RAM.Quartic BasisRAM

structure Screen {α : Type} (Γ : Formula.Context α) (t : α → Extension) : Prop where
  space : Shown Γ (fun i => (t i).b.2)
  coeff : Map Γ (fun i => (t i).d.2) (fun i => rowEndBasis (t i).b.2)
    (fun i => (t i).E.coeff.val.toLinearMap)

namespace Screen

variable {α : Type} {Γ : Formula.Context α} {t : α → Extension} (h : Screen Γ t)
    (hs : ∀ i, Forest.Series (t i).G)

include h

theorem liftFin (k : α → ℕ) : Screen (Γ.bindFin k) (fun z => t z.1) :=
  ⟨h.space.liftFin k,h.coeff.liftFin k⟩

variable (g : ∀ i, (t i).G)
    (hg : Word Γ (fun i => vector (rowEndBasis (t i).b.2) ((t i).E.lift (g i)).val))

include hg hs

theorem calculated (hne : ∀ i, g i ≠ 1) :
    Word Γ (fun i => vector (rowEndBasis (t i).b.2)
      (((t i).adjusted (hs i)).lift (g i)).matrix.val) := by
  let _ : ∀ i, Group.IsPerfect (t i).G := fun i => (hs i).perfect
  have w := Equations.solve (p := fun i => (t i).p) (M := fun i => (t i).M)
    (G := fun i => (t i).G) (n := fun i => (t i).b.1 * (t i).b.1) (m := fun i => (t i).d.1)
    (fun i => (t i).E) (fun i => (t i).d.2) (fun i => rowEndBasis (t i).b.2)
    h.space.endRing h.coeff g hg
  exact w.congr fun i => congrArg (fun x => vector (rowEndBasis (t i).b.2) (Units.val x))
    (nonidentity (t i).E (t i).d.2 (t i).b.2 (hne i)).symm

theorem adjusted (hone : Num Γ (fun i => bit (g i = 1))) :
    Word Γ (fun i => vector (rowEndBasis (t i).b.2)
      (((t i).adjusted (hs i)).lift (g i)).matrix.val) := by
  apply cases_word hone
  · apply (h.space.endRing.one.reindex Subtype.val).congr
    intro i
    rw [i.property,Adjustment.one]
    rfl
  let e := @Subtype.val α (fun i => g i ≠ 1)
  have f : Screen (Γ.reindex e) (fun i => t (e i)) :=
    ⟨h.space.reindex e,h.coeff.weaken (e := e) ⟨id,fun _ _ => rfl⟩⟩
  exact f.calculated (fun i => hs (e i)) (fun i => g (e i)) (hg.reindex e) (fun i => i.property)

theorem raw {d : α → ℕ} (hd : Num Γ d)
    (u : ∀ i, (t i).G →* Perm (d i)) (hu : ∀ i, Function.Injective (u i))
    (ht : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => (t i).axes.op ((t i).raw (hs i) (g i))) := by
  have hone : Num Γ (fun i => bit (g i = 1)) := by
    apply (bit_isZero (ht.distance_num (Scan.Table.identity hd) hd)).congr
    intro i
    rw [Scan.distance_eq,← map_one (u i),(hu i).eq_iff]
  have w := h.space.unpack _ (h.adjusted hs g hg hone)
  exact w.congr fun i => ((t i).axes.matrix_rows _).symm

end Screen

end GI.RAM.Auxiliary.SingleExponential.Components
