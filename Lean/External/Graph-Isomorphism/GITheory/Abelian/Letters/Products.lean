module

public import GITheory.Abelian.Letters.Embed
public import GITheory.Abelian.Letters.System

@[expose] public section

/-!
# The alternating block systems of a product
-/

namespace GI.Abelian.Letters

open Equiv

variable {I : Type*} [DecidableEq I] (m : I → ℕ)

abbrev Alt := ∀ i, alternatingGroup (Fin (m i))

abbrev sizes (i : I) := m i / 6

noncomputable def place (j : Positions (sizes m)) : alternatingGroup (Fin 6) →* Alt m :=
  (MonoidHom.mulSingle (fun i => alternatingGroup (Fin (m i))) j.1).comp (embed (block j.2))

theorem place_commute {i j : Positions (sizes m)} (h : i ≠ j) (x y : alternatingGroup (Fin 6)) :
    Commute (place m i x) (place m j y) := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,v⟩ := j
  by_cases hab : a = b
  · subst b
    have huv : u ≠ v := fun e => h (by rw [e])
    exact (embed_disjoint _ _ (block_disjoint huv) x y).map
      (MonoidHom.mulSingle (fun i => alternatingGroup (Fin (m i))) a)
  · exact Pi.mulSingle_commute hab _ _

theorem place_apply (i : I) (j : Fin (sizes m i)) (g : alternatingGroup (Fin 6)) :
    place m ⟨i,j⟩ g = Pi.mulSingle (M := fun i => alternatingGroup (Fin (m i))) i
      (embed (block j) g) := rfl

theorem place_conj (f : ∀ i, Perm (Fin (sizes m i))) (j : Positions (sizes m))
    (g : alternatingGroup (Fin 6)) :
    MulAut.conj (fun i => move (f i) : Alt m) (place m j g) =
      place m ((sigmaCongrRight f) j) g := by
  obtain ⟨i,j⟩ := j
  funext k
  simp only [MulAut.conj_apply,Pi.mul_apply,Pi.inv_apply,place_apply,sigmaCongrRight_apply]
  by_cases h : k = i
  · subst k
    rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
    exact embed_conj _ _ _ (move_apply (f i) j) _
  · rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h,mul_one,mul_inv_cancel]

namespace Template

variable {n : ℕ} (T : Template n)

def cycle : alternatingGroup (Fin 6) := ⟨T.x, Perm.mem_alternatingGroup.mpr T.even_x⟩

def flip : alternatingGroup (Fin 6) := ⟨T.y, Perm.mem_alternatingGroup.mpr T.even_y⟩

noncomputable def system : System (Positions (sizes m)) (Alt m) n where
  cycle j := place m j T.cycle
  flip j := place m j T.flip
  order j := by rw [← map_pow,show T.cycle^n = 1 from Subtype.ext T.order,map_one]
  involution j := by rw [← map_pow,show T.flip^2 = 1 from Subtype.ext T.involution,map_one]
  reverse j := by
    have h : T.flip * T.cycle * T.flip⁻¹ = T.cycle⁻¹ := Subtype.ext T.reverse
    rw [MulAut.conj_apply,← map_inv,← map_mul,← map_mul,h,map_inv]
  pair _ _ h := place_commute m h _ _
  mixed _ _ h := place_commute m h _ _
  flips _ _ h := place_commute m h _ _

theorem blocks_symmetric {H R : Type*} [Group H] [Ring R] (L : Lift H (Alt m) R) :
    ((T.system m).blocks L).Symmetric := by
  intro f
  apply System.blocks_implemented
  exact ⟨fun i => move (f i),fun j => place_conj m f j T.cycle,
    fun j => place_conj m f j T.flip⟩

end Template
end GI.Abelian.Letters
