module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bounded.Read

@[expose] public section

/-!
# Two different membership queries for a listed subgroup

The simple quotient uses left cosets and compares via the product
`g⁻¹ h`. The Schreier traversal for the Sylow preimage uses right
cosets and therefore compares via `g h⁻¹`.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Bounded

variable {α : Type} {Γ : Formula.Context α} {G H : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    {u : ∀ i, G i →* Perm (n i)} {f : ∀ i, G i →* H i}
variable {b : α → ℕ} (v : ∀ i, H i →* Perm (b i))
    (hv : ∀ i, Function.Injective (v i)) (into : Convert Γ u (fun i => (v i).comp (f i)))
    (hb : Num Γ b) (l : ∀ i, List (H i)) (hl : PermList Γ (fun i => (l i).map (v i)))

include hv into hb

theorem compares_of_convert : Compares Γ u f := by
  intro β Δ e r he g k hg hk
  have hn := hb.pull (Δ := Δ) e r he
  have h₁ := into.atPoint e r he g hg
  have h₂ := into.atPoint e r he k hk
  apply (bit_isZero (h₁.distance_num h₂ hn)).congr
  intro z
  simp only [Scan.distance_eq,MonoidHom.comp_apply,(hv _).eq_iff]

include hl

theorem comap_matches :
    Seed.Matches Γ (fun i => cosets ((listGroup (l i)).comap (f i)))
      (fun _ => QuotientGroup.mk 1) u := by
  intro β Δ e r he g k hg hk
  have hn := hb.pull (Δ := Δ) e r he
  have h₁ := into.atPoint e r he g hg
  have h₂ := into.atPoint e r he k hk
  have hs : PermList Δ (fun z => (l (e z)).map (v (e z))) := Word.pull hl e r he
  apply (hs.member (h₁.mul (h₂.inv hn) hn) hn).congr
  intro z
  simp only [cosets_iff,Subgroup.mem_comap,MonoidHom.comp_apply,listGroup_map,
    map_mul (f _),map_inv (f _),← map_inv (v _),← map_mul (v _),Subgroup.mem_map_iff_mem (hv _)]

theorem quotient_compares [∀ i, (listGroup (l i)).Normal] :
    Compares Γ u (fun i => (QuotientGroup.mk' (listGroup (l i))).comp (f i)) := by
  intro β Δ e r he g k hg hk
  have hn := hb.pull (Δ := Δ) e r he
  have h₁ := into.atPoint e r he g hg
  have h₂ := into.atPoint e r he k hk
  have hs : PermList Δ (fun z => (l (e z)).map (v (e z))) := Word.pull hl e r he
  apply (hs.member ((h₁.inv hn).mul h₂ hn) hn).congr
  intro z
  simp only [MonoidHom.comp_apply,listGroup_map,← map_inv,← map_mul,
    Subgroup.mem_map_iff_mem (hv _),QuotientGroup.mk'_apply,QuotientGroup.eq]

end Bounded
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

