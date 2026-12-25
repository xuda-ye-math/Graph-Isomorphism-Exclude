module

public import GIReduce.Bound.LogSquared.Factors.Piece

@[expose] public section

/-!
# The first nonabelian piece gives a short chief factor
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

namespace FirstLayer
open GI.Service GI.ChiefStep
variable (hp : ρ.Primitive)

variable (ha : ¬ IsMulCommutative (piece D ρ hp).sub)

def factor : Factor n ⊥ (piece D ρ hp).sub where
  lower := []
  upper := (piece D ρ hp).gens
  low := by simp [listGroup]
  high := (piece D ρ hp).generated
  lower_length := Nat.zero_le _
  upper_length := (piece D ρ hp).length.trans_eq (by rw [Fintype.card_fin])
  chief := ⟨bot_lt_iff_ne_bot.mpr (piece D ρ hp).ne,fun K hk _ hu =>
    ((piece D ρ hp).kind.resolve_left ha).minimal K hk hu⟩

abbrev bottom := (⊥ : Subgroup ρ.toPerm.range).comap (cover D ρ).project

def lifted : Factor s (bottom D ρ) (upper D ρ hp) :=
  (cover D ρ).factor (factor D ρ hp ha)

include ha in
theorem nonabelian : ¬ IsMulCommutative (sectionGroup (bottom D ρ) (upper D ρ hp)) := by
  intro h
  have := (Pull.abelian (cover D ρ).project (cover D ρ).onto).mp h
  let q := QuotientGroup.mk' (⊥ : Subgroup ρ.toPerm.range)
  have hq := q.ker_eq_bot_iff.mp (QuotientGroup.ker_mk' _)
  let A := (piece D ρ hp).sub
  let e : A ≃* sectionGroup ⊥ A := MulEquiv.ofBijective (q.subgroupMap A)
    ⟨q.subgroupMap_injective _ hq,q.subgroupMap_surjective _⟩
  exact ha (Pull.commutative e this)

include ha in
theorem narrow (hn : n ≤ N) : Factor.ShortPower (bottom D ρ) (upper D ρ hp) N := by
  let A := (piece D ρ hp).sub
  have hm : MinimalNormal A := (piece D ρ hp).kind.resolve_left ha
  obtain ⟨T,_,_,_,_,I,_,_,⟨e⟩⟩ := hm.power ha
  let σ := RightAction.ofPerm ρ.toPerm.range.subtype
  have hf : Function.Injective σ.toPerm := (points ρ).faithful
  have ht := hp.range.normal_transitive hf A hm.nontrivial
  obtain ⟨a,_,_⟩ := hp.nontrivial.exists_pair_ne
  have hz := (Simple.transitive_product (Simple.powerAction σ e)
    (Simple.power_transitive e ht) (Simple.power_faithful e hf) a).1
  rw [Nat.card_fin] at hz
  have hi := (Nat.le_log_of_pow_le (by decide : 1 < 2) (hz.trans hn)).trans (Nat.log_le_clog _ _)
  have hj := (MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' (⊥ : Subgroup ρ.toPerm.range))
  apply (cover D ρ).short (K := ⊥) (U := A)
  exact Factor.ShortPower.of_equiv ((A.equivMapOfInjective _ hj).symm.trans e) (by omega)

end FirstLayer

end GI.LogSquared.Wide.Factors
end
