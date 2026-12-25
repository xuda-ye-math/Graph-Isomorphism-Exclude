module

public import GIReduce.Bound.LogSquared.OneSided.Rebase

@[expose] public section

/-!
# All short cluster comparisons use a full independent operand
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
variable (D : Scope R H) (r : Rates) (t : Tables.Input G)
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (x : Cells H n) (v : H)
    (hi : μ.ker ≤ D.embed.range) (hc : Rectangle (entries x))
    (hv : Row.Rows (μ.ker.comap D.embed) x)

include hc hv in
theorem independent (z : (p.grid a x v).Assignment) :
    (Wreath.map (Fin (p.children a).points.length) (μ.comp D.embed)).ker ≤
      listGroup z.coset.generators := by
  apply (stable_iff _ (some z.coset)).mp _ _ rfl
  change Stable _ z.coset.solutions
  rw [p.left_exact a x v z hc]
  intro g y hg hy i
  obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hy
  rw [Wreath.mul_base,Wreath.mul_outer,ho,one_mul,inv_one]
  exact hv _ _ (hg i) (hb i)

include hi hc hv in
theorem short (hk : (p.children a).points.length ≤ k) (hd : (p.children a).points.length ≤ d) :
    SoundAt d μ (D.short r t p a x v hk) := by
  unfold Scope.short
  split
  · intro f _ _ hw
    exact False.elim (List.not_mem_nil hw)
  rename_i b he
  intro f hf q hq
  apply hf q hq
  simp only [Scope.shortSend,Query.requests,List.mem_singleton] at hq
  subst q
  let z := (p.grid a x v).success he
  exact rebase D hi (p.request D.base a x v hk z) hd (independent D p a x v hc hv z)

end GI.LogSquared.Wide.OneSided
end
