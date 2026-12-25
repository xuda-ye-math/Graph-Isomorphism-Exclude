module

public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Prefix

@[expose] public section

/-!
# Capped index comparisons on the original generators

For a candidate prefix use the restricted subgroup to compare reached
cosets. The bounded traversal records overflow by an empty list. A cap
one less than the threshold therefore gives the exact threshold test.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM

open Formula First First.Image
open GI.Faithful (Perm)
open GI.Position.Batches First.Quartic.Inflation First.Affine.Chart
open First.Quartic.LabelScheme GI.Auxiliary.SingleExponential.Components.Covering

variable {α : Type} {Γ : Context α} {s t : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

variable [∀ i, Finite (G i)] (π : ∀ i, G i →* Perm (s i))
    (K : ∀ i, Subgroup (G i)) (k : ∀ i, List (K i)) (hk : ∀ i, listGroup (k i) = ⊤)
    (hs : Num Γ s) (hb : Num Γ (fun i => 2^s i))
    (hκ : PermList Γ (fun i => (k i).map ((π i).comp (K i).subtype)))
    (ht : Num Γ t)

include hk hs hb hκ ht

theorem gate_bit (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => π i (g i))) :
    Num Γ (fun i => bit (g i ∈ level (π i) (K i) (t i))) := by
  have a := block_list (G := fun i => K i) (fun i => (π i).comp (K i).subtype)
    hs ht hb k hκ
  have m := PermList.member a (restrict π hs ht g hg) hs
  exact (bit_and (stable_bit π hs ht g hg) m).congr fun i =>
    congrArg bit (propext (gate_iff (π i) (t i) (K i) (k i) (hk i) (g i)).symm)

theorem gate_matches : Seed.Matches Γ (fun i => cosets (level (π i) (K i) (t i)))
    (fun _ => QuotientGroup.mk 1) π := by
  intro β Δ e r hr g h hg hh
  have a := hs.pull e r hr
  have b := ht.pull e r hr
  have c : Scan.Table Δ (fun i => π (e i) (g i * (h i)⁻¹)) :=
    Word.congr (hg.mul (hh.inv a) a) fun i => by simp only [map_mul,map_inv]
  have m := gate_bit (fun i => π (e i)) (fun i => K (e i)) (fun i => k (e i))
    (fun i => hk (e i)) a (hb.pull e r hr) (Word.pull hκ e r hr) b _ c
  exact m.congr fun _ => congrArg bit (propext (cosets_iff _ _ _).symm)

variable (l : ∀ i, List (G i)) (hl : ∀ i, listGroup (l i) = ⊤)
    (hg : PermList Γ (fun i => (l i).map (π i))) {R : α → ℕ} (hr : Num Γ R)
    (hR : ∀ i, 1 ≤ R i)
include hl hg hr hR

theorem large :
    Num Γ (fun i => bit (R i ≤ (level (π i) (K i) (t i)).index)) := by
  classical
  let d := fun i => R i - 1
  let J := fun i => level (π i) (K i) (t i)
  have hd : Num Γ d := hr.sub (Num.const _ 1)
  have a := Seed.limited_word (fun i => cosets (J i)) (fun _ => QuotientGroup.mk 1)
    π l hs hd hd hg (gate_matches π K k hk hs hb hκ ht)
  apply (bit_isZero (PermList.count a)).congr
  intro i
  rw [List.length_map]
  apply congrArg bit
  apply propext
  rw [← not_ne_iff,Seed.limited_ne,bounded_iff _ _ (hl i)]
  change ¬ (J i).index ≤ R i - 1 ↔ R i ≤ (J i).index
  have := hR i
  omega

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
