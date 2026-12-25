module

public import GITheory.LogSquared.Classical.Climb
public import GITheory.LogSquared.Classical.Complement
public import GITheory.LogSquared.Classical.RestrictForm

@[expose] public section

/-!
# Rank induction for a chain of parabolic parameters

There are no representations, chosen characters, quotient maps or
dimension-drop estimates among the geometric data of a step. The
induction hypothesis concerns all simple modules of the smaller group.
-/

namespace GI.LogSquared.Classical.Twist.Data
open TensorProduct Multiplicative Module
universe u

variable {G H L A : Type*} [Group G] [Group H] [Group L] [MulAction G A]

def AllTracks (K : Type u) [Field K] (A : Type*) [MulAction G A]
    (ι : H →* G) (ℓ q a j : ℕ) : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module K X] [FiniteDimensional K X] [Nontrivial X]
    (ρ : H →* (X ≃ₗ[K] X)), Simple (fun g => ρ g) →
    ∃ t, Track A ι ρ ℓ q a j t ∧ (20 ≤ j → ρ ≠ 1 → 0 < t)

variable {K : Type u} [Field K] {ℓ q a j : ℕ} {ι : H →* G} {κ : L →* H}

theorem AllTracks.small (hj : 16 ≤ j) (hs : j ≤ 19) (v : Fin j → A)
    (hv : ∀ g, (∀ i, ι g • v i = v i) → g = 1) : AllTracks K A ι ℓ q a j := by
  intro X _ _ _ _ ρ _
  refine ⟨0,Track.stop A ι ρ hj hs v ?_,by omega⟩
  exact fun g h => by rw [hv g h,map_one]

variable {U Z B C : Type} [AddCommGroup U] [AddCommGroup Z] [AddCommGroup B]
    [AddCommGroup C] [Fintype U] [Fintype Z] [Fintype B] [MulAction G B]
    [IsAlgClosed K] [Group.IsPerfect H] [Group.IsPerfect L]

theorem AllTracks.next (tail : AllTracks K A (ι.comp κ) ℓ q a j)
    (hq : 0 < q) (ha : a ≤ 4) (hj : 16 ≤ j)
    (v : Fin a → A) (hv : ∀ g, (∀ i, ι g • v i = v i) → ∃ l, κ l = g)
    (P : Parameters κ U Z) {S : Type*} [Group S] [IsSimpleGroup S]
    (f : H →* S) (hf : Function.Surjective f) (hk : f.ker ≤ Subgroup.center H)
    (hz : f (P.center P.test) ≠ 1) (hc : (Nat.card Z : K) ≠ 0)
    (hu : (Fintype.card U : K) ≠ 0) (hd : q^j ≤ Fintype.card U)
    (hb : (Fintype.card B : K) ≠ 0) (hex : ∀ b : B, ℓ • b = 0) (hm : Marked G A B 2)
    (i : U →+ B) (δ : G → (B ≃+ B)) (hδ : ∀ g b, δ g b = g • b)
    (full : ∀ (χ : Multiplicative Z →* Kˣ) (hχ : χ P.test ≠ 1), ∃ E : Data B C K,
      (∀ g z w, E.phase (δ g z) (δ g w) = E.phase z w) ∧
      ∀ l, Summand (P.data χ hχ) E i (P.shift l) (δ (ι (κ l))))
    (sg : Sections K G) (sl : Sections K L) :
    AllTracks K A ι ℓ q a (j+a) := by
  intro X _ _ _ _ ρ _
  by_cases hr : ρ = 1
  · refine ⟨0,Track.stop A ι ρ (by omega) (Nat.zero_le 19) Fin.elim0 ?_,fun _ h => (h hr).elim⟩
    exact fun _ _ => by rw [hr]; rfl
  obtain ⟨χ,hχ,hn⟩ := P.active ρ f hf hk hz hr hc
  obtain ⟨E,he,hs⟩ := full χ hχ
  have hp : E.Preserves δ := ⟨fun g k z => by rw [hδ,hδ,hδ,mul_smul],he⟩
  let D := P.data χ hχ
  have hm' := restriction_preserves D E i P.shift δ (ι.comp κ) hp hs
  obtain ⟨V,_,_,_,_,R,β,hR,hV,hsize,hβ⟩ := D.realize P.shift hu hm' sl
  obtain ⟨W,_,_,_,_,T,σ,hT,hW,hcard,hσ⟩ := E.realize δ hb hp sg
  obtain ⟨Y,_,_,_,τ,π,_,hi,ho,hπ,hcost⟩ := P.quotient ρ χ hχ hn hc hu R hR hV β hβ
  obtain ⟨b,hb',_,ht⟩ := D.restriction E R T hR hT hu hV hW P.shift
    (fun l => δ (ι (κ l))) hs β (σ.comp (ι.comp κ)) hβ (fun l => hσ _)
  obtain ⟨t,hy,_⟩ := tail Y τ hi
  let F : Factors B C ℓ σ := ⟨E,T,δ,hδ,hex,hT,hcard,hσ⟩
  exact ⟨t+1,Track.step ι κ ρ β τ σ F hm v hv π ho hπ b hb' ht hq ha
    (hd.trans hsize.le) hcost hy,fun _ _ => Nat.succ_pos _⟩

end GI.LogSquared.Classical.Twist.Data
