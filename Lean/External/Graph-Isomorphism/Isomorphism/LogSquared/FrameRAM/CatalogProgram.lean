module

public import Isomorphism.LogSquared.FrameRAM.CatalogSpace

@[expose] public section

/-! # Compute the local supplement by two polynomial loops -/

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

namespace LocalSylow
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
    (hn : Num Γ n)

open scoped _root_.Classical
variable (C : ∀ i, Catalog (G i)) (s : ∀ i, List (G i))
    (hc : PermList Γ (fun i => (C i).xs.map (u i)))
    (hs : PermList Γ (fun i => (s i).map (u i)))

include faithful hn hc hs

theorem scan :
    PermList Γ (fun i => ((C i).pass (s i) (n i)).map (u i)) := by
  have count := Atom.Probe.count (l := s) (f := fun i => ⇑(u i)) hs
  apply loop u hn (fun i => (C i).pass (s i)) hn (count.add (hn.mul hn)) hs
    (fun i j _ => (C i).pass_space _ _ (faithful i) (Nat.le_add_right _ _)
      (Nat.le_add_left _ _) j)
  intro β Δ e inc j hj old
  have h := Atom.Prime.factor (hj.add (Num.const _ 2)) (fun _ => by simp)
  exact update (fun i => u (e i)) (fun i => faithful (e i)) (hn.weaken inc)
    (fun i => C (e i)) (fun i => (C (e i)).pass (s (e i)) (j i).val)
    (Word.weaken hc inc) old h (fun i => Catalog.tested (j i).val)

theorem finish :
    PermList Γ (fun i => ((C i).repeatPass (s i) (n i) (n i*n i)).map (u i)) := by
  have count := Atom.Probe.count (l := s) (f := fun i => ⇑(u i)) hs
  apply loop u hn (fun i => (C i).repeatPass (s i) (n i)) (hn.mul hn)
    (count.add (hn.mul hn)) hs
    (fun i j _ => (C i).space _ _ (faithful i) (Nat.le_add_right _ _)
      (Nat.le_add_left _ _) j)
  intro β Δ e inc j _ old
  apply Word.congr (scan (fun i => u (e i)) (fun i => faithful (e i)) (hn.weaken inc)
    (fun i => C (e i)) (fun i => (C (e i)).repeatPass (s (e i)) (n (e i)) (j i).val)
    (Word.weaken hc inc) old)
  intro i
  simp only [Catalog.repeatPass,Function.iterate_succ_apply']

end LocalSylow

end GI.LogSquared.FrameRAM
end
