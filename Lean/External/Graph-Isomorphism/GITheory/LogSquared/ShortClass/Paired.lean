module

public import GITheory.LogSquared.ShortClass.Linear

@[expose] public section

/-!
# A rank-two root in a paired block

Both the orthogonal and the unitary models contain the indicated
block. The degree estimate uses an extension field of degree k.
-/

set_option autoImplicit false
namespace GI.LogSquared.ShortClass
open Matrix GI.ClassicalGroup GI.Simple GI.LogSquared.Models
open scoped MatrixGroups

variable {T : Type} [Group T] [Finite T] [Nontrivial T] {d : ℕ}

theorem paired (h : PairedLinear.{0,0} T 4) (hd : EmbedsSym d T) : Has T (d^64) := by
  obtain ⟨k,_,F,Z,_,_,_,_,_,σ,G,q,hg,hq,hk,hz⟩ := h
  let f := (block (ι := Pair k) σ Z).codRestrict G hg
  have hf : Function.Injective f :=
    fun _ _ he => block_injective σ (congrArg Subtype.val he)
  obtain ⟨E,_,_,p,hp,he⟩ := extension F k
  let a := q.comp (f.comp p)
  have ha : a ≠ 1 := by
    intro hh
    exact root_ne (f.comp p) (hf.comp hp) q hk (show (0 : Fin 2) ≠ 1 by decide)
      (show a _ = 1 from DFunLike.congr_fun hh _)
  have hv : Nat.card (Space (Pair k) F Z) ≤ Nat.card E ^ 8 := by
    rw [he]
    exact space_bound hz
  have hij : (Sum.inl 0 : Pair k) ≠ Sum.inr 0 := by simp
  obtain ⟨v,ℓ,hr⟩ := block_rank (Z := Z) σ hij
  have hx := root_ne f hf q hk hij
  have hh := Simple.LowRank.order_class G.subtype Subtype.val_injective q hq a ha hv
    _ hx le_rfl (show Simple.LowRank G.subtype _ 2 from ⟨v,ℓ,hr⟩)
  have hE := (hd.field_size (LinearRoot.central (f.comp p) (hf.comp hp) q hk) (by decide)).trans
    (double_degree hd)
  refine ⟨_,hx,hh.1.trans ?_⟩
  exact (Nat.pow_le_pow_left hE _).trans_eq (pow_mul d 2 32).symm

theorem cheap (h : Cheap T) (hd : EmbedsSym d T) : Has T (d^orderPower) := by
  obtain ⟨x,hx⟩ := exists_ne (1 : T)
  refine ⟨x,hx,?_⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective _ (Subtype.val_injective)).trans (h hd)

theorem classical_case (h : ClassicalFamily T) (hd : EmbedsSym d T) :
    Has T (d ^ orderPower) := by
  have hu : Has T (d^64) → Has T (d^orderPower) := by
    rintro ⟨x,hx,hc⟩
    exact ⟨x,hx,hc.trans (Nat.pow_le_pow_right (by have := hd.two_le; omega)
      ((by decide : 64 ≤ 2*248^2).trans (le_max_left _ _)))⟩
  rcases h with hl|hs|hw|ho
  · exact hu (linear hl hd)
  · exact hu (symplectic hs hd)
  · rcases hw.root_or_paired with hr|hp
    · exact cheap (fun {_} hf => root_cheap hr hf) hd
    exact hu (paired hp hd)
  rcases ho.root_or_paired with hr|hp
  · exact cheap (fun {_} hf => root_cheap hr hf) hd
  exact hu (paired hp hd)

end GI.LogSquared.ShortClass
