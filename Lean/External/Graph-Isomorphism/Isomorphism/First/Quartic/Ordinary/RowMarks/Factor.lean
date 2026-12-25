module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Axes
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Slices
public import GIMachine.Quartic.Affine.Height.Kernel

@[expose] public section

/-!
# Selecting a simple projection from its slot

A slot index already witnesses that the number of slots is positive.
Reading a single projection therefore does not require a positivity
assumption on the whole family of frames.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Height

section Selection

variable {α : Type} {Γ : Formula.Context α} {n : α → ℕ}

theorem select_word {w : (Σ i, Fin (n i)) → Bits}
    (h : Word (Γ.bindFin n) w) (k : ∀ i, Fin (n i)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => w ⟨i,k i⟩) := by
  apply (hk.add (Num.const Γ 1)).ones.letWord
  apply h.pull (fun i => ⟨i,k i⟩) (fun i => i)
  rintro (_ | i) x <;> rfl

theorem select_factor {v : α → Atom.View} {s : ∀ i, List (v i).G}
    {l : ∀ i, List (MapAt (v i))}
    (h : Visible Γ v s l) (k : ∀ i, Fin (l i).length) (hk : Num Γ (fun i => (k i).val)) :
    Known Γ v s (fun i => (l i).get (k i)) :=
  ⟨select_word h.items.degree.ones k hk,select_word h.items.images k hk⟩

end Selection

variable {α : Type} {Γ : Formula.Context α} {x : α → Layers.Input}

theorem lift_given (h : Layers.Given Γ x) (n : α → ℕ) :
    Layers.Given (Γ.bindFin n) (fun z => x z.1) :=
  ⟨h.degree.liftFin n,h.measure.liftFin n,h.frame.liftFin n⟩

variable (h : Layers.Given Γ x) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (a : ∀ i, Fin (x i).F.m) (ha : Num Γ (fun i => (a i).val))

include h hp ha

theorem local_data :
    Local Γ (fun i => (x i).F) (fun i => (x i).F.roots) ∧
    Local Γ (fun i => (x i).F) (fun i => (x i).F.localKernel (a i)) := by
  have r := h.kernel (fun i => (a i).pos)
  exact ⟨Layers.Visible.roots (F := fun i => (x i).F) r,
    Layers.Visible.localKernel (F := fun i => (x i).F) h.size h.parts.1 hp r h.relations a ha⟩

include o

theorem factor_data :
    Visible Γ (fun i => domain (query (x i).F (a i)))
      (fun i => ((x i).F.filtration (a i)).roots) (fun i => ((x i).F.factors (a i)).maps) := by
  obtain ⟨hr,hk⟩ := local_data h hp a ha
  exact factorData o (fun i => (x i).F) a h.size hr hk

theorem factor_roots :
    Shown Γ (fun i => domain (query (x i).F (a i)))
      (fun i => ((x i).F.filtration (a i)).roots) := by
  obtain ⟨hr,hk⟩ := local_data h hp a ha
  exact factorRoots o (fun i => (x i).F) a h.size hr hk

theorem factor_flag (b : Bool) :
    Num (Γ.bindFin fun i => ((x i).F.factors (a i)).maps.length)
      (fun z => bit ((x z.1).F.axisLate ⟨a z.1,z.2⟩ = b)) := by
  obtain ⟨hr,hk⟩ := local_data h hp a ha
  exact flag (axisLate o (fun i => (x i).F) a h.size hr hk) b

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
