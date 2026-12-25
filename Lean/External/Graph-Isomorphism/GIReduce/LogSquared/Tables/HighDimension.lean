module

public import GIReduce.LogSquared.Tables.LinearComplete
public import GIReduce.LogSquared.Tables.BoundedPower

@[expose] public section

/-!
# All model tags below the leaf exponent fit the order test
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open Matrix GI.Tables GI.LogSquared.Models
open scoped MatrixGroups
open _root_.CFSG.Open GI.Simple.ClassicalBridge

variable {T F : Type} [Group T] [Field F] [Finite F] [DecidableEq F] [DecidableEq T]
    {b : Parameter} {d n r B E : ℕ} (D : Listing T)

omit [DecidableEq F] in
theorem cover_bound {G I : Type} [Group G] [DecidableEq G] [Fintype I] [DecidableEq I]
    (u : G →* GL I F) (hu : Function.Injective u) (w : CoverTable G)
    (hc : Checked D.elements w) (h : Nat.card I ≤ b.m) :
    Nat.card T ≤ Nat.card F^(b.m*b.m) := by
  let _ := Fintype.ofList w.rows w.all
  let z : Decoded D.all w := w.result_some hc D.all
  have hl := Nat.card_le_card_of_surjective z.readout z.onto
  have he := Nat.card_le_card_of_injective (fun g : G => (u g).val)
    (fun _ _ e => hu (Units.ext e))
  rw [Matrix.card_matrix] at he
  exact (hl.trans he).trans (Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul h h))

omit [DecidableEq F] [Field F] [Finite F] [DecidableEq T] in
theorem vector_scale (hs : Sizes T F b.m) (hd : EmbedsSym d T)
    (hb : d^16 ≤ B) (hn : B < n) (he : n^r ≤ E)
    (ht : E < Nat.card T) (hu : Nat.card T ≤ Nat.card F^(b.m*b.m)) : r < b.m := by
  by_contra! h
  rw [pow_mul] at hu
  have hq := (hs.vectors hd).trans (hb.trans hn.le)
  exact ht.not_ge (hu.trans ((Nat.pow_le_pow_left hq _).trans
    ((Nat.pow_le_pow_right (by omega) h).trans he)))

theorem tag_bound (s : CoverTable F) (t : Tag F b.m)
    (hc : Certified D.elements s b t) : Nat.card T ≤ Nat.card F^(b.m*b.m) := by
  cases t with
  | sl =>
    exact cover_bound (b := b) (F := F) D SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective
      (special s b.m) hc (Nat.card_fin _).le
  | sp =>
    exact cover_bound (b := b) (F := F) D (StatedSp (b.m/2) F).subtype (Subgroup.subtype_injective _)
      (spTable s (b.m/2)) hc (by rw [Nat.card_sum,Nat.card_fin]; omega)
  | su =>
    exact cover_bound (b := b) (F := F) D (StatedSU b.m (b.p^(b.a/2)) F).subtype (Subgroup.subtype_injective _)
      (suTable s b.m (b.p^(b.a/2))) hc (Nat.card_fin _).le
  | quad A =>
    exact cover_bound (b := b) (F := F) D (matrixOmega (value A)).subtype (Subgroup.subtype_injective _)
      (orthogonalTable s A) hc (Nat.card_fin _).le

end GI.LogSquared.Star
