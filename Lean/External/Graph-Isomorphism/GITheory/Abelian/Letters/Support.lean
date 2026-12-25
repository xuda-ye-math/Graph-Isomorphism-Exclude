module

public import GITheory.Abelian.Letters.Canonical
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# Short supports for central extensions of products of alternating groups

All dimensions are measured over the stated coefficient field. Neither
faithfulness nor simplicity of the module is needed. The last assertion
uses the derived subgroup of the entire inverse image, so it is
independent of any choices of lifts.
-/

namespace GI.Abelian.Letters

open Module
open scoped commutatorElement

variable {I H F V : Type*} [Fintype I] [Group H] [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] {m : I → ℕ}

def lifted (q : H →* Alt m) (b : ∀ i, Finset (Fin (m i))) :=
  (pointGroup m b).comap q

def rigid (q : H →* Alt m) (b : ∀ i, Finset (Fin (m i))) := ⁅lifted q b,lifted q b⁆

structure Support (L : Lift H (Alt m) (End F V)) where
  letters : ∀ i, Finset (Fin (m i))
  size : ∑ i, (letters i).card ≤ 22 * Nat.clog 2 (finrank F V)
  labels : (∏ i, (m i).choose (letters i).card) ≤ (finrank F V)^144
  op : End F V
  nonzero : op ≠ 0
  lifts : pointGroup m letters ≤ (L.fixes op).map L.q

namespace Support

omit [Module.Finite F V]

variable {L : Lift H (Alt m) (End F V)} (S : Support L)

theorem stable : rigid L.q S.letters ≤ L.fixes S.op := L.derived_fixes S.lifts

theorem vector : ∃ v : V, v ≠ 0 ∧ ∀ g ∈ rigid L.q S.letters, (L.f g : End F V) v = v := by
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp S.nonzero
  exact ⟨S.op x,hx,fun _ hg => DFunLike.congr_fun
    (show (_ : End F V) * S.op = S.op from S.stable hg) x⟩

theorem projective (x : V) (g : H) (hg : L.q g ∈ pointGroup m S.letters) :
    ∃ a ∈ L.q.ker, (L.f g : End F V) (S.op x) = (L.f a : End F V) (S.op x) := by
  obtain ⟨h,hh,he⟩ := S.lifts hg
  refine ⟨g*h⁻¹,?_,?_⟩
  · rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have hp : (L.f h⁻¹ : End F V) * S.op = S.op := (L.fixes _).inv_mem hh
  rw [map_mul,Units.val_mul,mul_apply_eq_comp,← mul_apply_eq_comp (L.f h⁻¹ : End F V),hp]

end Support

namespace Template

variable [DecidableEq I] {n : ℕ} (T : Template n)
    (L : Lift H (Alt m) (End F V)) (s : Finset (Positions (sizes m)))

theorem dimension_bound (hn : (n : F) ≠ 0) (hs : ((T.system m).blocks L).Maximal s) :
    (∏ i, (sizes m i).choose (fiber s i).card) * 2^s.card ≤ (finrank F V)^2 := by
  have h := ((T.system m).blocks L).slots_bound F hn
    ((T.system m).blocks_order L) (T.blocks_symmetric m L) hs
  unfold End at h
  rwa [finrank_linearMap,← sq] at h

theorem kept_bound (hn : (n : F) ≠ 0) (hs : ((T.system m).blocks L).Maximal s) :
    s.card ≤ 2 * Nat.clog 2 (finrank F V) := by
  have hp : 0 < ∏ i, (sizes m i).choose (fiber s i).card :=
    Finset.prod_pos (fun i _ => Nat.choose_pos (fiber_le m s i))
  have h := (Nat.le_mul_of_pos_left _ hp).trans (T.dimension_bound L s hn hs)
  have hc := Nat.clog_mono_right 2 (h.trans (Nat.pow_le_pow_left
    (Nat.le_pow_clog (by decide : 1 < 2) _) _))
  rwa [← pow_mul,Nat.clog_pow _ _ (by decide),Nat.clog_pow _ _ (by decide),Nat.mul_comm] at hc

noncomputable def support (hm : ∀ i, 6 ≤ m i) (hn : (n : F) ≠ 0)
    (hs : ((T.system m).blocks L).Maximal s) : Support L where
  letters := reserve m s
  size := (reserve_total m s hm).trans ((Nat.mul_le_mul_left 11
    (T.kept_bound L s hn hs)).trans (by rw [← Nat.mul_assoc]))
  labels := (labels_bound m s).trans ((Nat.pow_le_pow_left (T.dimension_bound L s hn hs) _).trans
    (by rw [← pow_mul]))
  op := T.picked m s L
  nonzero := hs.nonzero
  lifts := T.point_lifts m s L hs

end Template
end GI.Abelian.Letters
