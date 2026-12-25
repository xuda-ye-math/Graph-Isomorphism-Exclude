module

public import GIE.Backend.Cells
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # A quotient by the first factor of a four-point regular action -/

noncomputable section
namespace GIE.Backend

open GI GI.LogSquared.Explicit

/-- The exhaustive presentation is used only for small tests. Algorithms always read
their lists of generators explicitly. -/
def present {v : ℕ} (P : Subgroup (Equiv.Perm (Fin v))) (D : Subgroup P)
    [D.Normal] : Cover (Fin v) := by
  classical
  let u := (Finset.univ : Finset P).toList
  let k := u.filter fun x => x ∈ D
  have hu : listGroup u = ⊤ := by
    simp [listGroup,u]
  have hk : listGroup k = D := by
    simp [listGroup,k,u]
  exact ⟨P,u,hu,D,inferInstance,k,hk⟩

namespace FourPoints

abbrev C := Multiplicative (ZMod 2)
abbrev L := C × C

def labels : L ≃ Fin 4 := Fintype.equivFinOfCardEq (by
  simp [L,C,Fintype.card_prod,Fintype.card_multiplicative,ZMod.card])

def move : L →* Equiv.Perm (Fin 4) :=
  (Equiv.Perm.viaEmbeddingHom labels.toEmbedding).comp (MulAction.toPermHom L L)

theorem faithful : Function.Injective move := by
  apply (Equiv.Perm.viaEmbeddingHom_injective labels.toEmbedding).comp
  intro x y h
  have he : x * (1 : L) = y * 1 := DFunLike.congr_fun h 1
  simpa using he

def view : L ≃* move.range :=
  MulEquiv.ofBijective move.rangeRestrict
    ⟨fun _ _ h => faithful (congrArg Subtype.val h),move.rangeRestrict_surjective⟩

def second := (MonoidHom.snd C C).comp view.symm.toMonoidHom

def cover : Cover (Fin 4) := present move.range second.ker

theorem first_factor (x y : C) : view (x,y) ∈ cover.denominator ↔ y = 1 := by
  change view (x,y) ∈ second.ker ↔ _
  rw [MonoidHom.mem_ker]
  change (view.symm (view (x,y))).2 = 1 ↔ _
  rw [view.symm_apply_apply]

theorem denominator_strict : ⊥ < cover.denominator ∧ cover.denominator < ⊤ := by
  obtain ⟨x,hx⟩ := exists_ne (1 : C)
  refine ⟨lt_of_le_not_ge bot_le ?_,lt_of_le_not_ge le_top ?_⟩
  · intro h
    have he : view (x,1) = 1 := h ((first_factor x 1).mpr rfl)
    exact hx (congrArg Prod.fst (view.injective (he.trans view.map_one.symm)))
  · intro h
    exact hx ((first_factor 1 x).mp (h (Subgroup.mem_top _)))

theorem kernel_all : (fixed cover 1).toPerm.ker = ⊤ := by
  apply top_unique
  intro g _
  exact ((fixed cover 1).ker_iff_fixed g).mpr (fun _ => rfl)

theorem bound : GammaHat 5 cover.denote := small_cover cover (by decide)

end FourPoints

/-- The two transpositions detect an accidental reversal of the wire convention. -/
theorem three_points :
    let ρ := RightAction.ofPerm (MonoidHom.id (Equiv.Perm (Fin 3)))
    let g := Equiv.swap (0 : Fin 3) 1
    let h := Equiv.swap (1 : Fin 3) 2
    ρ.act 0 (g*h) = 2 ∧ ρ.act 0 (h*g) = 1 ∧ ρ.toPerm (g*h) 2 = 0 := by
  decide

end GIE.Backend
end
