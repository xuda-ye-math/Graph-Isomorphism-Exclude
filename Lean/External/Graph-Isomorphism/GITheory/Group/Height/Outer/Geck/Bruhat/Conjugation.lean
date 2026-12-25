module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Basic

@[expose] public section

/-!
# Conjugating the root subgroups and their normalizers
-/

namespace GI.Geck.Bruhat

open Subgroup
open scoped Pointwise

variable {G ι : Type*} [Group G] {g x : G} {K L : Subgroup G}

theorem conjSub_one (K : Subgroup G) : conjSub 1 K = K :=
  mem_normalizer_iff_map_conj_eq.mp (one_mem _)

theorem conjSub_mul (a b : G) (K : Subgroup G) :
    conjSub (a*b) K = conjSub a (conjSub b K) := by
  change MulAut.conj (a*b) • K = MulAut.conj a • (MulAut.conj b • K)
  rw [map_mul,mul_smul]

theorem conjSub_sup (g : G) (K L : Subgroup G) :
    conjSub g (K ⊔ L) = conjSub g K ⊔ conjSub g L :=
  Subgroup.map_sup _ _ _

theorem conjSub_iSup {α : Sort*} (g : G) (f : α → Subgroup G) :
    conjSub g (⨆ i, f i) = ⨆ i, conjSub g (f i) :=
  Subgroup.map_iSup _ _

theorem conjSub_mono (g : G) (h : K ≤ L) : conjSub g K ≤ conjSub g L :=
  Subgroup.map_mono h

theorem mem_conjSub : x ∈ conjSub g K ↔ g⁻¹*x*g ∈ K :=
  Subgroup.mem_map_equiv

theorem conjSub_mem (g : G) (hx : x ∈ K) : g*x*g⁻¹ ∈ conjSub g K :=
  Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hx

theorem conjSub_eq_self (h : g ∈ normalizer K) : conjSub g K = K :=
  mem_normalizer_iff_map_conj_eq.mp h

theorem conjSub_normalizer (g : G) (K : Subgroup G) :
    conjSub g (normalizer K) = normalizer (conjSub g K) := by
  ext x
  rw [mem_conjSub,mem_normalizer_iff_map_conj_eq,mem_normalizer_iff_map_conj_eq]
  change conjSub (g⁻¹*x*g) K = K ↔ conjSub x (conjSub g K) = conjSub g K
  rw [conjSub_mul,conjSub_mul]
  change (MulAut.conj g⁻¹) • conjSub x (conjSub g K) = K ↔
    conjSub x (conjSub g K) = MulAut.conj g • K
  rw [map_inv,inv_smul_eq_iff]

theorem disjoint_conjSub (g : G) :
    Disjoint (conjSub g K) (conjSub g L) ↔ Disjoint K L := by
  have h (g : G) (K L : Subgroup G) (hd : Disjoint K L) :
      Disjoint (conjSub g K) (conjSub g L) := by
    apply disjoint_def.mpr
    intro x hx hy
    have he := disjoint_def.mp hd (mem_conjSub.mp hx) (mem_conjSub.mp hy)
    exact (map_eq_one_iff (MulAut.conj g)⁻¹ (MulAut.conj g)⁻¹.injective).mp he
  refine ⟨fun hd => ?_,h g K L⟩
  have hd' := h g⁻¹ _ _ hd
  rwa [← conjSub_mul,← conjSub_mul,inv_mul_cancel,conjSub_one,conjSub_one] at hd'

end GI.Geck.Bruhat
