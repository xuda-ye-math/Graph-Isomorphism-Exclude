module

public import Isomorphism.LogSquared.CoordinateRAM.Offset

@[expose] public section

/-! # Testing all fixed spectral positions without active-slot oracles -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.LabelScheme

theorem Widths.pull (w : Widths Γ y) {β : Type} {Δ : Formula.Context β}
    (e : β → α) (inc : Inclusion Γ Δ e) : Widths Δ (fun b => y (e b)) := by
  intro δ Θ p t j hj
  exact w (Δ := Θ) (e ∘ p) ⟨t.port ∘ inc.port,
    fun r a => (t.value _ a).trans (inc.value r _)⟩ j hj

theorem listed_all {X : Type} {l : List X} (hl : Listing l) (p : X → Prop) :
    (∀ j : Fin l.length, p (l.get j)) ↔ ∀ a, p a := by
  refine ⟨fun h a => ?_, fun h j => h (l.get j)⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (hl.full a)
  exact h j

def linesMatch (z : ChiefJob) (g : z.N.G) (i j : Index z) :=
  ∀ k, z.D.testLine k g (lineDigit z i k) (lineDigit z j k) = true

variable (w : Widths Γ y) (g : ∀ b, (y b).N.G)
    (hg : Scan.Table Γ (fun b => (y b).act (g b)))
    (i j : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val))

include h w hg hi hj

theorem testLines : Num Γ (fun b => bit (linesMatch (y b) (g b) (i b) (j b))) := by
  let n := fun b => (y b).D.lineSlots.length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have v := h.pull _ inc
  have u : Widths (Γ.bindFin n) (fun z => y z.1) := w.pull _ inc
  let p := fun b k => (y b).D.testLine k (g b)
    (lineDigit (y b) (i b) k) (lineDigit (y b) (j b) k) = true
  have w' := layers v
  have num := Num.finIndex Γ n
  have test := w'.lineComparison (fun z => (y z.1).D.lineSlots.get z.2)
    (w'.lineAt (j := Sigma.snd) num) (fun z => g z.1) (hg.liftFin n)
    (fun z => lineDigit (y z.1) (i z.1) ((y z.1).D.lineSlots.get z.2))
    (fun z => lineDigit (y z.1) (j z.1) ((y z.1).D.lineSlots.get z.2))
    (readableLine v u (fun z => i z.1) Sigma.snd (hi.liftFin n) num)
    (readableLine v u (fun z => j z.1) Sigma.snd (hj.liftFin n) num)
  apply (bit_forall (q := fun b k => p b ((y b).D.lineSlots.get k))
    (layers h).lineLength test).congr
  exact fun b => congrArg bit (propext (listed_all (y b).D.lineSlots_spec (p b)))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
