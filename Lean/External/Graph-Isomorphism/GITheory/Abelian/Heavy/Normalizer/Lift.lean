module

public import GITheory.Abelian.Heavy.Normalizer.Subdirect
public import GITheory.Abelian.Heavy.Normalizer.Residual
public import GITheory.Group.Height.Outer.Order.Basic
public import GITheory.Group.Semisimple.Family

@[expose] public section

/-!
# The exceptional simple coordinate

A normal perfect lift of a simple group through a central kernel is
contained in N or centralizes N. When the simple group has more elements
than the module, the size of that simple group cancels from the
normalizer bound.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.RadicalFree GI.Linear Subgroup
open scoped GI.Linear

variable {C Q T G : Type} [Group C] [Group Q] [Group T] [Group G]
    [IsSimpleGroup T] [Group.IsPerfect T] {p : C →* Q} {f : T →* Q}
    (D : Lift p f) (hz : p.ker ≤ center C)

include hz in
theorem lift_alternative (u : D.L →* G) [u.range.Normal] (N : Subgroup G) [N.Normal] :
    u.range ≤ N ∨ u.range ≤ centralizer (N : Set G) := by
  by_cases h : (N.comap u).map D.proj = ⊤
  · left
    have ht := D.minimal _ h
    rintro _ ⟨x,rfl⟩
    exact (show x ∈ N.comap u from ht.symm ▸ mem_top _)
  right
  have hn := (show (N.comap u).Normal from inferInstance).map D.proj D.onto
  have hk : N.comap u ≤ center D.L := by
    rw [← D.kernel_center hz,← Subgroup.map_eq_bot_iff]
    exact hn.eq_bot_or_eq_top.resolve_right h
  have hc : u.range ≤ centralizer ((u.range ⊓ N : Subgroup G) : Set G) := by
    rintro _ ⟨a,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨⟨b,rfl⟩,hb⟩
    rw [← map_mul,← map_mul,mem_center_iff.mp (hk hb) a]
  have := Group.IsPerfect.ofSurjective u.rangeRestrict_surjective
  have hd := centralizes_derived le_rfl hc
  rwa [commutator_eq_self] at hd

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)}

omit [Finite V] in
theorem normal_range (u : G →* H) (hn : Clifford.Normalized (H.subtype.comp u) H) :
    u.range.Normal := by
  constructor
  rintro _ ⟨a,rfl⟩ g
  obtain ⟨b,hb⟩ := hn g a
  exact ⟨b,Subtype.ext hb.symm⟩

include hz in
theorem large_lift [Finite T] {c : ℕ} (bound : Simple.OuterOrder.{0} c)
    (hp : Linear.Primitive H) (u : D.L →* H) (hu : Function.Injective u)
    (hn : Clifford.Normalized (H.subtype.comp u) H) (hl : Nat.card V < Nat.card T)
    (N : Subgroup H) [N.Normal] :
    Nat.card (H ⧸ envelope N) ≤ Nat.card V ^ (c+1) := by
  let σ := H.subtype.comp u
  have hi : Function.Injective σ := H.subtype_injective.comp hu
  have : Finite D.L := Finite.of_injective _ hu
  have hT := Nat.card_le_card_of_surjective _ D.onto
  have hσ := hT.trans (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).le
  have horder := hn.order hp hi (hl.trans_le hσ)
  have hd := GammaHat.of_surjective D.proj D.onto (GammaHat.of_injective σ hi Linear.gamma)
  have haut := D.aut_card hz
  rw [automorphism_order T] at haut
  have := normal_range u hn
  have hle : u.range ≤ envelope N := (lift_alternative D hz u N).elim
    (fun h => h.trans le_sup_left) (fun h => h.trans le_sup_right)
  have henv : Nat.card T ≤ Nat.card (envelope N) :=
    hT.trans ((Nat.card_congr (MonoidHom.ofInjective hu).toEquiv).le.trans (card_le_of_le hle))
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := T))
  calc
    _ ≤ Nat.card (H ⧸ envelope N) * Nat.card (envelope N) := Nat.mul_le_mul_left _ henv
    _ = Nat.card H := (card_eq_card_quotient_mul_card_subgroup _).symm
    _ ≤ Nat.card V * (Nat.card V ^ c * Nat.card T) :=
      horder.trans (Nat.mul_le_mul_left _ (haut.trans
        (Nat.mul_le_mul_right _ (bound T _ hd.simple))))
    _ = _ := by rw [← mul_assoc,← pow_succ']

end GI.Abelian.Heavy.Normalizer
