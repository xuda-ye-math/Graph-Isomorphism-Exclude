module

public import Isomorphism.LogSquared.LocalRAM.ChiefScanStep

@[expose] public section

/-! # A bounded scan of the whole ordered transversal -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Refinement

open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
open GI.RAM.First.Affine.Chart.Seed
open GI.LogSquared.Wide.BuildChain GI.ChiefStep
variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (B U : ∀ i, Level (v i))
    (hn : Num Γ (fun i => (v i).n))
    (hg : PermList Γ (fun i => (s i).map (v i).act))
    (hb : Given Γ v B) (hu : Given Γ v U)

set_option maxHeartbeats 290000 in
include hn hg hb hu in
theorem scan_word (l : ∀ i, List (v i).G)
    (hl : PermList Γ (fun i => (l i).map (v i).act)) :
    Given Γ v (fun i => BuildChain.scan (v i).D (s i) (hs i) (B i) (l i) (U i)) := by
  let k := fun i => (l i).length
  let t := fun i j => BuildChain.scan (v i).D (s i) (hs i) (B i) ((l i).take j) (U i)
  let w := fun i j => (Codec.permutation (v i).n).list.put ((t i j).gens.map (v i).act)
  let Δ := (Γ.bindFin k).adjoin (fun z => w z.1 z.2.val)
  have hk : Num Γ k := hl.count.congr (fun _ => List.length_map _)
  have start : Word Γ (fun i => w i 0) := by
    apply Word.congr hu
    intro i
    simp only [w,t,List.take_zero,BuildChain.scan]
  have now : Given Δ (fun z => v z.1) (fun z => t z.1 z.2.val) := Word.input Δ none
  have inc : Inclusion Γ Δ Sigma.fst := ⟨fun j => some (some j),fun _ _ => rfl⟩
  have g := Atom.Probe.entries (l := l) (f := fun i => (v i).act) hl hn
  have step := once (Γ := Δ) (fun z => v z.1) (fun z => s z.1) (fun z => hs z.1)
    (fun z => B z.1) (fun z => t z.1 z.2.val) (hn.weaken inc) (Word.weaken hg inc) (Word.weaken hb inc) now
    (fun z => (l z.1).get z.2) (Word.pull (Δ := Δ) g id some (fun _ _ => rfl))
  have next : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    apply Word.congr step
    intro z
    simp only [w,t,List.take_succ_eq_append_getElem z.2.isLt,scan_append,List.get_eq_getElem]
  have sq := (hn.mul hn).congr (fun i => (pow_two (v i).n).symm)
  have size : ∀ i j, j ≤ k i → (w i j).length ≤ Atom.Probe.space (v i).n ((v i).n^2) := by
    intro i j _
    apply Atom.Probe.list_size
    rw [List.length_map,← (v i).size]
    exact (t i j).short
  have term := Word.iterateFin (v := w) start hk next (Atom.Probe.space_num hn sq) size
  apply Word.congr term
  intro i
  simp only [w,t,k,List.take_length]

end Refinement

end GI.LogSquared.Wide.Wire.TablesRun
end
