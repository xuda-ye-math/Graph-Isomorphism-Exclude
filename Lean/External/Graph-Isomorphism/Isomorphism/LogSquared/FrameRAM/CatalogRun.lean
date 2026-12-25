module

public import Isomorphism.LogSquared.FrameRAM.CatalogStep

@[expose] public section

/-! # Compute a complete compressed normalizer step in the original numbering -/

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
variable {p : α → ℕ} (hp : Num Γ p) (pr : ∀ i, (p i).Prime)
include hn faithful hc hs hp pr

theorem update :
    PermList Γ (fun i => ((C i).update (s i) (p i)).map (u i)) := by
  let _ : ∀ i, Finite (G i) := fun i => Finite.of_injective _ (faithful i)
  let J := fun i => listGroup (s i)
  let v := fun i => (u i).comp (J i).subtype
  let t := fun i => asMembers (J i) (s i) rfl
  let N := fun i => (C i).N (s i) (p i)
  have ht : PermList Γ (fun i => (t i).map (v i)) := by
    apply Word.congr hs
    intro i
    simp only [t,asMembers,List.map_map]
    exact congrArg (Codec.permutation _).list.put
      (List.attach_map_val (l := s i) (f := ⇑(u i))).symm
  have cap := Atom.Probe.count (l := fun i => (C i).xs) (f := fun i => ⇑(u i)) hc
  have hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (N i))
      (fun _ => QuotientGroup.mk 1) v :=
    RowScan.matchesOfTest v hn N (recognize u faithful hn C s hc hs hp pr)
  have raw : PermList Γ (fun i => ((C i).raw (s i) (p i)).map (v i)) :=
    Solvable.Selection.small_word N v t (fun i g => decide (g ∈ N i))
      (fun _ _ => decide_eq_true_iff) hn cap ht
      (fun i => ((C i).cost (s i) (p i) (pr i)).trans (C i).cover) hm
  apply Word.congr (raw.compressed hn)
  intro i
  dsimp only [Catalog.update,compressGenerators]
  rw [← Window.compress_map (u i) (faithful i) groupMember_spec groupMember_spec,
    List.map_map]
  rfl

end LocalSylow

end GI.LogSquared.FrameRAM
end
