module

public import Isomorphism.LogSquared.FrameRAM.CoreTest

@[expose] public section

/-! # Filter a supported list by normal-core membership -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Subgroup

namespace LocalCore
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
    (hn : Num Γ n)

open scoped _root_.Classical
variable (s : ∀ i, List (G i)) {b : α → ℕ}
    (hb : Num Γ b) (hs : PermList Γ (fun i => (s i).map (u i)))
    (top : ∀ i, listGroup (s i) = ⊤) (L : ∀ i, Subgroup (G i)) (test : RowScan.Test u L Γ)
include hn faithful hb hs top test

theorem filter (l : ∀ i, List (G i)) (hl : PermList Γ (fun i => (l i).map (u i)))
    (sm : ∀ i x, x ∈ l i → (reps (s i) x (b i)).length ≤ b i) :
    PermList Γ (fun i => ((l i).filter fun g => decide (g ∈ (L i).normalCore)).map (u i)) := by
  let m := fun i => (l i).length
  have count := Atom.Probe.count (l := l) (f := fun i => ⇑(u i)) hl
  have v := Atom.Probe.entries (l := l) (f := fun i => ⇑(u i)) hl hn
  have test' : RowScan.Test (fun z => u z.1) (fun z => L z.1) (Γ.bindFin m) := by
    intro β Δ e inc g hg
    exact test (e := Sigma.fst ∘ e) ⟨inc.port ∘ some,fun k z => inc.value (some k) z⟩ g hg
  have w := check (Γ := Γ.bindFin m) (G := fun z => G z.1) (fun z => u z.1)
    (fun z => faithful z.1) (hn.liftFin m) (fun z => s z.1) (hb.liftFin m) (hs.liftFin m)
    (fun z => (l z.1).get z.2) v (fun z => sm z.1 _ (List.get_mem ..))
    (fun z => top z.1) (fun z => L z.1) test'
  have r := Atom.Probe.singleIf
    (p := fun z => decide ((l z.1).get z.2 ∈ (L z.1).normalCore) = true) v
    (w.congr (fun _ => congrArg bit decide_eq_true_eq.symm))
  apply Word.congr (Atom.Probe.collect (l := l)
    (fun i x => if decide (x ∈ (L i).normalCore) then [u i x] else []) count r)
  intro i
  simp only [Atom.Probe.filter_eq]

end LocalCore

end GI.LogSquared.FrameRAM
end
