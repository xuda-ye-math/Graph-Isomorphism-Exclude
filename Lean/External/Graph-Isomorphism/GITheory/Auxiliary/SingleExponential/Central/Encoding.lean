module

public import GITheory.Position.Batches.Coefficients
public import GIModel.Action
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# An exact operator encoding

An allowed map is arbitrary, possibly singular. Unique extension implies
preservation of units by taking a common power of the group label and the
map on the designated summand. This argument needs no formula for inverses.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Encoding

open Module GI.Position.Batches MulOpposite

variable {F G Ω W U : Type} [Field F] [Group G] [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U]

def Intertwines (ρ : RightAction G Ω) (ops : Ω → End F U) (g : G) (V : End F U) : Prop :=
  ∀ l u, V (ops l u) = ops (ρ.act l g) (V u)

def Over (ι : W →ₗ[F] U) (S : End F W) (V : End F U) : Prop :=
  ∀ w, V (ι w) = ι (S w)

structure Exact (ρ : RightAction G Ω) (ops : Ω → End F U) (ι : W →ₗ[F] U)
    (allow : G → End F W → Prop) : Prop where
  injective : Function.Injective ι
  restrict : ∀ {g V}, Intertwines ρ ops g V → ∃ S, allow g S ∧ Over ι S V
  extend : ∀ {g S}, allow g S → ∃ V, Intertwines ρ ops g V ∧ Over ι S V
  unique : ∀ {g S V V'}, Intertwines ρ ops g V → Intertwines ρ ops g V' →
    Over ι S V → Over ι S V' → V = V'

variable {ρ : RightAction G Ω} {ops : Ω → End F U} {ι : W →ₗ[F] U}
    {allow : G → End F W → Prop}

theorem Intertwines.one : Intertwines ρ ops 1 1 :=
  fun l _ => by rw [ρ.act_one]; rfl

theorem Intertwines.pow {g : G} {a : RowEnd F U} (h : Intertwines ρ ops g a.unop)
    (n : ℕ) : Intertwines ρ ops (g ^ n) (a ^ n).unop := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one
  | succ n ih =>
    intro l u
    rw [pow_succ,pow_succ,ρ.act_mul,row_mul,row_mul,ih,h]

theorem Over.pow {a : RowEnd F W} {b : RowEnd F U} (h : Over ι a.unop b.unop)
    (n : ℕ) : Over ι (a ^ n).unop (b ^ n).unop := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact fun _ => rfl
  | succ n ih =>
    intro w
    rw [pow_succ,pow_succ,row_mul,row_mul,ih,h]

namespace Exact

variable (h : Exact ρ ops ι allow)

include h

theorem induced {g : G} {S : End F W} {V : End F U} (hv : Intertwines ρ ops g V)
    (hs : Over ι S V) : allow g S := by
  obtain ⟨T,ht,he⟩ := h.restrict hv
  have e : S = T := LinearMap.ext fun w => h.injective ((hs w).symm.trans (he w))
  exact e.symm ▸ ht

theorem iff (g : G) (S : End F W) :
    allow g S ↔ ∃ V, Intertwines ρ ops g V ∧ Over ι S V :=
  ⟨h.extend,fun ⟨_,hv,hs⟩ => h.induced hv hs⟩

omit h in
private theorem rows (F W : Type) [Field F] [AddCommGroup W] [Module F W] [Finite W] :
    Finite (RowEnd F W)ˣ :=
  Finite.of_injective (fun a : (RowEnd F W)ˣ => (a.val.unop : W → W))
    (fun _ _ e => Units.ext (row_ext (congrFun e)))

theorem unit [Finite G] [Finite W] {g : G} {S : (RowEnd F W)ˣ} {V : End F U}
    (hv : Intertwines ρ ops g V) (hs : Over ι S.val.unop V) : IsUnit (op V) := by
  have := rows F W
  let n := Nat.card (G × (RowEnd F W)ˣ)
  have he : (g,S) ^ n = 1 := pow_card_eq_one'
  have hg : g ^ n = 1 := congrArg Prod.fst he
  have hp : S.val ^ n = 1 := congrArg Units.val (show S ^ n = 1 from congrArg Prod.snd he)
  have ha := Intertwines.pow (a := op V) hv n
  have hb := Over.pow (b := op V) hs n
  rw [hg] at ha
  rw [hp] at hb
  exact IsUnit.of_pow_eq_one (unop_injective (h.unique ha .one hb (fun _ => rfl))) Nat.card_pos.ne'

theorem unit_induced [Finite U] {S : End F W} {V : (RowEnd F U)ˣ}
    (he : Over ι S V.val.unop) : IsUnit (op S) := by
  have := rows F U
  let n := Nat.card (RowEnd F U)ˣ
  have hp : V.val ^ n = 1 := congrArg Units.val (show V ^ n = 1 from pow_card_eq_one')
  have ha := Over.pow (a := op S) he n
  rw [hp] at ha
  exact IsUnit.of_pow_eq_one (row_ext fun w => h.injective (ha w).symm) Nat.card_pos.ne'

end Exact

end GI.Auxiliary.SingleExponential.Central.Encoding
