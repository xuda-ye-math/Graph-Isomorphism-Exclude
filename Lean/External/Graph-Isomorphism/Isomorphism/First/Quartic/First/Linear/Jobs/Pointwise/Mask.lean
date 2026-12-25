module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Layout
public import GIReduce.Abelian.Types.Clip

@[expose] public section

/-!
# Paired sifting gives the exact permutation on each owned row

The paired algorithm is free to choose any lift. Locality of the
original action makes every such choice agree on the requested row.
On other rows its masked input is the identity. The same locality
property fixes points without owners for every element of the kernel.
-/

namespace GI.Abelian.Types.Masking

open GI.Abelian.Preliminary

variable {H I U Q : Type} [Group H] [Group U] [Group Q] {n : ℕ} [DecidableEq I]
    (j : (I → H) →* U) (φ : U →* Equiv.Perm (Fin n))
    (rows : List I) (s : List H) (C : Cover.Chart φ.range Q I n) (L : C.Layout)

theorem masked (hr : ∀ i, i ∈ rows) (hs : listGroup s = ⊤)
    (hφ : C.view.ρ.toPerm = φ.range.subtype)
    (hclip : C.clip = restrict j φ rows s)
    (hker : ∀ z, C.top (φ.rangeRestrict z) = 1 → z ∈ j.range)
    (fix : ∀ f y, (∀ i, L.owner y = some i → f i = 1) → φ (j f) y = y) :
    L.Masked := by
  have pre (x : C.top.ker) : x.val ∈ (φ.rangeRestrict.comp j).range := by
    obtain ⟨z,hz⟩ := φ.rangeRestrict_surjective x.val
    obtain ⟨f,hf⟩ := hker z ((congrArg C.top hz).trans x.property)
    exact ⟨f,(congrArg φ.rangeRestrict hf).trans hz⟩
  constructor
  · intro x y hy
    obtain ⟨f,hf⟩ := pre x
    rw [hφ,← hf]
    exact fix f y (by simp [hy])
  · intro i x y
    obtain ⟨f,hf,hc⟩ := clip_eq (chartDomain φ.range).ρ (List.finRange n)
      (chartDomain φ.range).faithful List.mem_finRange _ rows s hr hs
      (Direct.singleton i) x.val (pre x)
    rw [hφ,hclip]
    change φ.range.subtype
      (clip (chartDomain φ.range).ρ (List.finRange n) _ rows s (Direct.singleton i) x.val) y = _
    rw [← hc,← hf]
    change φ (j (mask (Direct.singleton i) f)) y =
      if L.owner y = some i then φ (j f) y else y
    split
    · rename_i hy
      have he := fix (f⁻¹ * mask (Direct.singleton i) f) y (by
        intro r h
        have ri := Option.some.inj (h.symm.trans hy)
        subst r
        simp [mask,Direct.singleton])
      rw [map_mul,map_inv,map_mul,map_inv,Equiv.Perm.mul_apply] at he
      exact (φ (j f)).symm_apply_eq.mp he
    · rename_i hy
      apply fix
      intro r h
      have ri : r ≠ i := by rintro rfl; contradiction
      simp [mask,Direct.singleton,ri]

end GI.Abelian.Types.Masking
