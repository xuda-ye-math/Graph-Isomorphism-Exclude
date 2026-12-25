module

public import GIReduce.Bound.LogSquared.OneSided.Build

@[expose] public section

/-!
# Admissibility for a transitive action determined by active letters
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
open GI.Tables.Label GI.Tables.Label.Orbit
variable {b v : ℕ} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} {A : Finset (Fin n)} {τ : RightAction H (Fin b)} {i : Fin b}
    (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (z : Restriction τ i p A k v) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ ρ.toPerm.ker)
    (hs : ∀ j, (p.children j).points.length ≤ d)
    (hmode : ∃ h a, z.mode = Active.letters h a)

include hf hs hmode in
theorem built : Ready d (μ.ker.comap S.embed) (z.build S r t).plan := by
  obtain ⟨h,a,he⟩ := hmode
  rw [Restriction.build,he]
  exact Ready.letters S hf hs _ _ h a _ _ _ le_top

include hi hf hs hmode in
theorem solve (hd : 1 ≤ d) (hk : d ≤ k) (x : Cells H b)
    (ht : ∀ j, ∃ g, τ.act i g = j) (hc : Compatible τ (entries x))
    (hv : Row.Rows (μ.ker.comap S.embed) x) :
    SoundAt d μ (z.solve S r t (hd.trans hk) x) := by
  have he := distinct τ _ i S.base.generated ht
  exact charge (charge (plan hd hk S r t _ hi _ (built S r t z hf hs hmode)
    _ _ _ (T := entries x) ⟨he,he,common _ _ _,common _ _ _,hc.ternary,
      moves τ _ i S.base.generated ht _ hc⟩ (fun _ _ _ _ => rfl) hv))

end GI.LogSquared.Wide.OneSided
end
