module

public import GITheory.Table.Label.Coordinates
public import GITheory.Table.Label.Letters

@[expose] public section

/-!
# Exact kernels of coordinate actions

An automorphism of a direct power is determined by its permutation
of factors and its maps on their entries. Numbered elements detect
both pieces. Natural letters detect both as well, since their local
permutations induce the transported automorphisms. The proof uses no
bound or solvability assumption for outer automorphisms.
-/

namespace GI.Tables.Label

open GI.Simple Columns Decode

variable {H T : Type} [Group H] [Group T] {a b v : ℕ}

namespace Factors

variable [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T]
    (δ : H →* MulAut (Fin a → T)) (t : T) (ht : t ≠ 1) (e : T ≃ Fin b)

theorem kernel : (points δ t ht e).toPerm.ker = δ.ker := by
  refine le_antisymm (same_kernel δ t ht e) ?_
  intro g hg
  have hi : δ g = MulAut.conj 1 := (MonoidHom.mem_ker.mp hg).trans (map_one _).symm
  apply ((points δ t ht e).ker_iff_fixed _).mpr
  intro y
  obtain ⟨i,x,rfl⟩ := exists_tag y
  obtain ⟨x,rfl⟩ := e.surjective x
  change move δ t e g (tag i (e x)) = _
  rw [move_tag,target_inner δ t ht g _ hi]
  have he : entry δ t i g x = x := by
    change transport δ t ht i g x = _
    rw [transport_inner δ t ht g _ hi i,Pi.one_apply,inv_one,map_one]
    rfl
  rw [he]

end Factors

namespace Letters

variable [IsSimpleGroup (Alt v)] [Group.IsPerfect (Alt v)]
    (hv : 7 ≤ v) (δ : H →* MulAut (Fin a → Alt v))

theorem inner_of_letters (g : H) (y : Fin a → Alt v)
    (ht : ∀ i, next hv δ i g = i)
    (he : ∀ i, letter hv δ i g = (y i).val⁻¹) : δ g = MulAut.conj y := by
  rw [← inv_inj,← map_inv,← map_inv]
  apply MulEquiv.ext
  intro z
  funext i
  have hf := Factors.evaluate δ (marker hv) (marker_ne hv) i g z
  rw [show Factors.target δ (marker hv) i g = i from ht i] at hf
  rw [← hf]
  change Factors.transport δ (marker hv) (marker_ne hv) i g (z i) = _
  rw [← letter_correct,he]
  rfl

theorem kernel : (points hv δ).toPerm.ker = δ.ker := by
  ext g
  rw [(points hv δ).ker_iff_fixed,MonoidHom.mem_ker]
  constructor
  · intro h
    have he (i : Fin a) (x : Fin v) :
        next hv δ i g = i ∧ letter hv δ i g x = x := by
      have hm := h (tag i x)
      rw [points_tag] at hm
      have hh := finProdFinEquiv.injective hm
      exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
    refine (inner_of_letters hv δ g 1 (fun i => (he i ⟨0,by omega⟩).1) ?_).trans (map_one _)
    exact fun i => Equiv.ext (fun x => (he i x).2)
  intro h y
  obtain ⟨i,x,rfl⟩ := exists_tag y
  rw [points_inner hv δ g 1 (h.trans (map_one _).symm)]
  rfl

end Letters

end GI.Tables.Label
