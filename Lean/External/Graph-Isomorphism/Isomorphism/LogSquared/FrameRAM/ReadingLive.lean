module

public import Isomorphism.LogSquared.FrameRAM.ReadingExact

@[expose] public section

/-! # Filter defined readings and compare representatives by their computed images -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Affine.Chart.Letters
open GI.LogSquared.Wide.Wire.CosetPlay
namespace Readings
variable {X Y : α → Type} [∀ i, DecidableEq (Y i)] {n : α → ℕ}
    (f : ∀ i, X i → Option (Y i)) (xs : ∀ i, List (X i)) (v : ∀ i, X i → Perm (n i))
    (hn : Num Γ n) (hv : PermList Γ (fun i => (xs i).map (v i)))

omit [∀ i, DecidableEq (Y i)] in
include hn hv in
theorem liveList (hit : Num (Γ.bindFin fun i => (xs i).length)
    (fun z => bit ((f z.1 ((xs z.1).get z.2)).isSome = true))) :
    PermList Γ (fun i => (live (f i) (xs i)).map (v i)) := by
  have h := Atom.Probe.singleIf
    (p := fun z => (f z.1 ((xs z.1).get z.2)).isSome = true)
    (Atom.Probe.entries (l := xs) (f := v) hv hn) hit
  apply Word.congr (Atom.Probe.collect (l := xs)
    (fun i x => if (f i x).isSome then [v i x] else [])
    (Atom.Probe.count (l := xs) (f := v) hv) h)
  intro i
  apply congrArg (Codec.permutation (n i)).list.put
  exact (Atom.Probe.filter_eq (v i) (xs i) (fun x => (f i x).isSome)).symm

omit [∀ i, DecidableEq (Y i)] in
def Comparable (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (x y : ∀ i, X (e i)),
    Scan.Table Δ (fun i => v (e i) (x i)) → Scan.Table Δ (fun i => v (e i) (y i)) →
    (∀ i, (f (e i) (x i)).isSome) → (∀ i, (f (e i) (y i)).isSome) →
    Num Δ (fun i => bit (f (e i) (x i) = f (e i) (y i)))

end Readings

end GI.LogSquared.FrameRAM
end
