module

public import GITheory.LogSquared.Classical.AmbientForm

@[expose] public section

/-!
# The representation-independent rank ladder

The flag records group and parameter data. In particular it does not
quantify over input modules or over algorithms. A central section is
requested for an arbitrary central extension of a specified group.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module GI.FiniteAlgebra Natural
universe u

def CentralSections (G : Type) [Group G] : Prop :=
  ∀ {D : Type u} [Group D] (f : D →* G), Function.Surjective f →
    f.ker ≤ Subgroup.center D → ∃ s : G →* D, ∀ g, f (s g) = g

theorem CentralSections.projective {G J : Type} [Group G] [Group J]
    (h : CentralSections.{u} G) {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (Q : ProjectiveRight K J V) (μ : G →* J) : Splits Q μ :=
  h _ (onto Q μ) (central Q μ)

theorem CentralSections.sections {G : Type} [Group G] (h : CentralSections.{u} G)
    (K : Type u) [Field K] : Sections K G :=
  fun _ _ _ _ _ Q => h.projective Q (MonoidHom.id G)

inductive Ladder {G : Type} [Group G] (A : Type*) [MulAction G A] (ℓ q a : ℕ) :
    {H : Type} → [Group H] → (H →* G) → ℕ → Prop where
  | small {H : Type} [Group H] {ι : H →* G} {j : ℕ}
      (hj : 16 ≤ j) (hs : j ≤ 19) (v : Fin j → A) (hv : ∀ g, (∀ i, ι g • v i = v i) → g = 1) :
      Ladder A ℓ q a ι j
  | next {H L S : Type} [Group H] [Group L] [Group S]
      [Group.IsPerfect H] [Group.IsPerfect L] [IsSimpleGroup S]
      {ι : H →* G} {κ : L →* H} {j : ℕ} (tail : Ladder A ℓ q a (ι.comp κ) j)
      (hj : 16 ≤ j) (v : Fin a → A) (hv : ∀ g, (∀ i, ι g • v i = v i) → ∃ l, κ l = g)
      {U Z B : Type} [AddCommGroup U] [AddCommGroup Z] [AddCommGroup B]
      [Fintype U] [Fintype Z] [Fintype B] [MulAction G B]
      (P : Parameters κ U Z) (f : H →* S) (hf : Function.Surjective f)
      (hk : f.ker ≤ Subgroup.center H) (hz : f (P.center P.test) ≠ 1)
      (hc : ∃ n, Nat.card Z = ℓ^n) (hu : ∃ n, Fintype.card U = ℓ^n)
      (hd : q^j ≤ Fintype.card U) (hb : ∃ n, Fintype.card B = ℓ^n)
      (hex : ∀ b : B, ℓ • b = 0) (hm : Marked G A B 2)
      (i : U →+ B) (δ : G → (B ≃+ B)) (hδ : ∀ g b, δ g b = g • b)
      (geom : AmbientForm ι P i δ) (sl : CentralSections.{u} L) :
      Ladder A ℓ q a ι (j+a)

theorem power_unit {K : Type*} [Field K] {ℓ m : ℕ} (hℓ : (ℓ : K) ≠ 0)
    (hm : ∃ n, m = ℓ^n) : (m : K) ≠ 0 := by
  obtain ⟨n,rfl⟩ := hm
  rw [Nat.cast_pow]
  exact pow_ne_zero n hℓ

theorem Ladder.tracks {G H : Type} [Group G] [Group H] {A : Type*} [MulAction G A]
    {ℓ q a j : ℕ} {ι : H →* G} (h : Ladder.{u} A ℓ q a ι j)
    {K : Type u} [Field K] [IsAlgClosed K]
    (sg : CentralSections.{u} G) (hℓ : (ℓ : K) ≠ 0) (hq : 0 < q) (ha : a ≤ 4) :
    AllTracks K A ι ℓ q a j := by
  induction h with
  | small hj hs v hv => exact AllTracks.small hj hs v hv
  | next tail hj v hv P f hf hk hz hc hu hd hb hex hm i δ hδ geom sl ih =>
    exact AllTracks.next ih hq ha hj v hv P f hf hk hz (power_unit hℓ hc)
      (power_unit hℓ hu) hd (power_unit hℓ hb) hex hm i δ hδ geom.full
      (sg.sections K) (sl.sections K)

end GI.LogSquared.Classical.Twist.Data
