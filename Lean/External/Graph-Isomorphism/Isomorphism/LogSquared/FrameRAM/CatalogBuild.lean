module

public import Isomorphism.LogSquared.FrameRAM.CatalogProgram

@[expose] public section

/-! # Build the local list from a supported subgroup and the full join -/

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


open GI.Position GI.RAM.First.Affine.Chart
open scoped _root_.Classical

def build {S : Type} [Group S] [Finite S] (l s : List S) (cap : ℕ)
    (h : Nat.card (listGroup s) ≤ cap) (hnorm : (listGroup l ⊓ listGroup s : Subgroup S).Normal) :
    Catalog S where
  K := listGroup l ⊓ listGroup s
  normal := hnorm
  xs := (Selection.listing s cap).filter (fun g => decide (g ∈ listGroup l))
  unique := (Selection.listing_nodup s cap).filter _
  covers g := by
    rw [List.mem_filter,Selection.listing_mem s cap h,decide_eq_true_eq,mem_inf,and_comm]

variable [∀ i, Finite (G i)] {cap : α → ℕ} (hc : Num Γ cap)
    (s : ∀ i, List (G i)) (hs : PermList Γ (fun i => (s i).map (u i)))
    (small : ∀ i, Nat.card (listGroup (s i)) ≤ cap i)

include hn faithful hc hs small

theorem listed :
    PermList Γ (fun i => (Selection.listing (s i) (cap i)).map (u i)) := by
  apply Seed.stages (fun i => regular (G i)) (fun _ => 1) u s hn hc hs
    (fun i => (Selection.listing_length (s i) _ (small i)).le.trans (small i))
  intro β Δ e r he g k hg hk
  apply (bit_isZero (hg.distance_num hk (hn.pull e r he))).congr
  intro z
  change _ = bit (1 * g z = 1 * k z)
  rw [one_mul,one_mul,Scan.distance_eq,(faithful _).eq_iff]

theorem catalog (l : ∀ i, List (G i)) (hl : PermList Γ (fun i => (l i).map (u i)))
    (normal : ∀ i, (listGroup (l i) ⊓ listGroup (s i) : Subgroup (G i)).Normal) :
    PermList Γ (fun i => (build (l i) (s i) (cap i) (small i) (normal i)).xs.map (u i)) :=
  filterBy u faithful hn l _ (listed u faithful hn hc s hs small) hl

end LocalSylow

end GI.LogSquared.FrameRAM
end
