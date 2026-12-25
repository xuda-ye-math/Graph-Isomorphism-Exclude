module

public import Isomorphism.LogSquared.FrameRAM.CoreOrbit

@[expose] public section

/-! # Check every attainable conjugate in the visible representation -/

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
    (x : ∀ i, G i) (hx : Scan.Table Γ (fun i => u i (x i)))
    (small : ∀ i, (reps (s i) (x i) (b i)).length ≤ b i)

include hn hx in
theorem action (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i => u i ((conjugation (G i)).act (x i) (g i))) := by
  apply Word.congr (((hg.inv hn).mul hx hn).mul hg hn)
  intro i
  simp only [conjugation,map_mul,map_inv]

include hn faithful hb hs hx small in
theorem orbit :
    PermList Γ (fun i => (reps (s i) (x i) (b i)).map (u i)) := by
  apply GI.RAM.First.Affine.Chart.Seed.stages (fun i => conjugation (G i)) x u s
    hn hb hs small
  intro β Δ e r he g k hg hk
  have hd := hn.pull (Δ := Δ) e r he
  have a := action (fun i => u (e i)) hd (fun i => x (e i)) (Word.pull hx e r he) g hg
  have c := action (fun i => u (e i)) hd (fun i => x (e i)) (Word.pull hx e r he) k hk
  apply (bit_isZero (a.distance_num c hd)).congr
  intro i
  simp only [Scan.distance_eq,(faithful _).eq_iff]

include hn hx in
theorem allTest (rs : ∀ i, List (G i)) (t : PermList Γ (fun i => (rs i).map (u i)))
    (L : ∀ i, Subgroup (G i)) (test : RowScan.Test u L Γ) :
    Num Γ (fun i => bit (∀ j : Fin (rs i).length,
      (conjugation (G i)).act (x i) ((rs i).get j) ∈ L i)) := by
  let m := fun i => (rs i).length
  have hm := Atom.Probe.count (l := rs) (f := fun i => ⇑(u i)) t
  have g := Atom.Probe.entries (l := rs) (f := fun i => ⇑(u i)) t hn
  have a := action (Γ := Γ.bindFin m) (G := fun z => G z.1) (n := fun z => n z.1)
    (fun z => u z.1) (hn.liftFin m) (fun z => x z.1) (hx.liftFin m)
    (fun z => (rs z.1).get z.2) g
  have p := test (e := Sigma.fst) (Δ := Γ.bindFin m) ⟨some,fun _ _ => rfl⟩
    (fun z => (conjugation (G z.1)).act (x z.1) ((rs z.1).get z.2)) a
  exact (GI.RAM.First.Quartic.LabelScheme.bit_forall
    (n := m) (q := fun i j => (conjugation (G i)).act (x i) ((rs i).get j) ∈ L i) hm p)

include hn faithful hb hs hx small in
theorem check (top : ∀ i, listGroup (s i) = ⊤) (L : ∀ i, Subgroup (G i))
    (test : RowScan.Test u L Γ) :
    Num Γ (fun i => bit (x i ∈ (L i).normalCore)) := by
  have t := orbit u faithful hn s hb hs x hx small
  exact (allTest u hn x hx (fun i => reps (s i) (x i) (b i)) t L test).congr
    fun i => congrArg bit (propext (criterion (s i) (x i) (b i) (L i) (top i) (small i)))

end LocalCore

end GI.LogSquared.FrameRAM
end
