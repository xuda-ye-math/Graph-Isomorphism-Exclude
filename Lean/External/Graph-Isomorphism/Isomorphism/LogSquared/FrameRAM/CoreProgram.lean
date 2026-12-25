module

public import Isomorphism.LogSquared.FrameRAM.CoreUnion

@[expose] public section

/-! # Compute the compressed normal join from small supported groups -/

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

variable [∀ i, Finite (G i)] {m : α → ℕ}
    (t : ∀ i, Fin (m i) → List (G i)) (hm : Num Γ m)
    (ht : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (m (e i)), Num Δ (fun i => (j i).val) →
      PermList Δ (fun i => (t (e i) (j i)).map (u (e i))))
    (small : ∀ i j, Nat.card (listGroup (t i j)) ≤ b i)
    (hnorm : ∀ i j, (listGroup (t i j)).Normal)

include hm ht small hnorm in
theorem gatherList :
    PermList Γ (fun i => (gather (b i) (L i) (t i)).map (u i)) := by
  let d := fun i => List.finRange (m i)
  let k := fun i => (d i).length
  let j := fun z : Σ i, Fin (k i) => (d z.1).get z.2
  let l := fun z => t z.1 (j z)
  have hj : Num (Γ.bindFin k) (fun z => (j z).val) :=
    (Num.finIndex Γ k).congr (fun z => by simp [d,j])
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hl := ht inc j hj
  have cmp : RowScan.Test (fun z => u z.1) (fun z => L z.1) (Γ.bindFin k) := by
    intro β Δ e c g hg
    exact test (e := Sigma.fst ∘ e) ⟨c.port ∘ some,fun a z => c.value (some a) z⟩ g hg
  have v := LocalSylow.listed (Γ := Γ.bindFin k) (fun z => u z.1) (fun z => faithful z.1)
    (hn.liftFin k) (hb.liftFin k) l hl (fun z => small _ (j z))
  have w := filter (Γ := Γ.bindFin k) (fun z => u z.1) (fun z => faithful z.1)
    (hn.liftFin k) (fun z => s z.1) (hb.liftFin k) (hs.liftFin k) (fun z => top z.1)
    (fun z => L z.1) cmp (fun z => Selection.listing (l z) (b z.1)) v (by
      intro z x hx
      have _ : (listGroup (l z)).Normal := hnorm _ (j z)
      exact bounded _ _ _ _ ((Selection.listing_mem _ _ (small _ (j z)) _).mp hx)
        (small _ (j z)))
  have all := Atom.Probe.collect (l := d)
    (fun i r => (piece (b i) (L i) (t i) r).map (u i))
    (hm.congr (fun _ => List.length_finRange.symm)) w
  apply Word.congr (all.compressed hn)
  intro i
  dsimp only [gather,compressGenerators]
  rw [← Window.compress_map (u i) (faithful i) groupMember_spec groupMember_spec,
    List.map_flatMap]

end LocalCore

end GI.LogSquared.FrameRAM
end
