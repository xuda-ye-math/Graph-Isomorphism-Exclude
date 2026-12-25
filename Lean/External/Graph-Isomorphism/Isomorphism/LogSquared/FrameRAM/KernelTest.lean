module

public import Isomorphism.LogSquared.FrameRAM.KernelCut

@[expose] public section

/-! # Run a small-index restriction without an external transversal -/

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

namespace SmallMeet
variable {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (faithful : ∀ i, Function.Injective (u i))
    (hn : Num Γ n)


variable {b : α → ℕ} (s : ∀ i, List (G i)) (hb : Num Γ b)
    (hs : PermList Γ (fun i => (s i).map (u i)))
open scoped _root_.Classical
include hn faithful hb hs

theorem compute (K : ∀ i, Subgroup (G i)) (hk : ∀ i, (K i).index ≤ b i)
    (test : RowScan.Test u K Γ) :
    PermList Γ (fun i => (restrict (s i) (K i) (b i)).map (u i)) := by
  let _ : ∀ i, Finite (G i) := fun i => Finite.of_injective _ (faithful i)
  let J := fun i => listGroup (s i)
  let v := fun i => (u i).comp (J i).subtype
  let t := fun i => asMembers (J i) (s i) rfl
  let N := fun i => target (s i) (K i)
  have ht : PermList Γ (fun i => (t i).map (v i)) := by
    apply Word.congr hs
    intro i
    simp only [t,asMembers,List.map_map]
    exact congrArg (Codec.permutation _).list.put
      (List.attach_map_val (l := s i) (f := ⇑(u i))).symm
  have ht' : RowScan.Test v N Γ := by
    intro β Δ e inc g hg
    exact test inc (fun i => (g i).val) hg
  have hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (N i))
      (fun _ => QuotientGroup.mk 1) v :=
    RowScan.matchesOfTest v hn N ht'
  have hr : PermList Γ (fun i => (raw (s i) (K i) (b i)).map (v i)) :=
    Solvable.Selection.small_word N v t (fun i g => decide (g ∈ N i))
      (fun _ _ => decide_eq_true_iff) hn hb ht
      (fun i => cost _ _ _ (hk i)) hm
  apply Word.congr (hr.compressed hn)
  intro i
  dsimp only [restrict,compressGenerators]
  rw [← Window.compress_map (u i) (faithful i) groupMember_spec groupMember_spec,
    List.map_map]
  rfl

end SmallMeet

end GI.LogSquared.FrameRAM
end
