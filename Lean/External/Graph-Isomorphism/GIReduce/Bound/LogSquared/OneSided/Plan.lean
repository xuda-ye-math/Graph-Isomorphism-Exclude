module

public import GIReduce.Bound.LogSquared.OneSided.Point

@[expose] public section

/-!
# Admissibility of short leaves is preserved by grouping and refinement
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
open GI.Tables.Label
def Ready (d : ℕ) (J : Subgroup H) : {M K : Subgroup H} → Scheme H M K → Prop
  | _, _, .point q => (∀ i, (q.children i).points.length ≤ d) ∧ J ≤ q.action.toPerm.ker
  | _, _, .group _ _ lo hi => Ready d J lo ∧ Ready d J hi
  | _, _, .refine (P := P) _ child => J ≤ P ∧ Ready d J child

variable {M K : Subgroup H} {I J : Type} [DecidableEq I] [DecidableEq J]
theorem plan (bound : 1 ≤ d) (hk : d ≤ k) (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ k)
    (hi : μ.ker ≤ S.embed.range) (D : Scheme H M K) (hp : Ready d (μ.ker.comap S.embed) D)
    (A : Side H I) (B : Side H J) (c : Label.Grid H I J) {T : I → J → Set H}
    (hs : Label.Sound M K A B T) (ha : Agrees A B c T) (hv : Complete (μ.ker.comap S.embed) T) :
    SoundAt d μ (D.run S r t hd A B c) := by
  induction D generalizing I J with
  | point p => exact point bound hk S r t hd hi p hp.1 hp.2 A B c hs ha hv
  | @group M N K n hn low high il ih =>
    let := n.member S
    rw [Ready] at hp
    rw [Scheme.run]
    unfold groupStep
    refine charge (bind (tabulate fun i _ j _ =>
      il hp.1 _ _ _ (hs.fiber N i j) (ha.fiber N i j) hv) fun f hf => ?_)
    refine ih hp.2 _ _ _ (hs.groups hn) ?_ (hv.grouped A B N)
    exact tabulate_exact _ _ _ f _ (fun i _ j _ => low.correct S r t hd f _ _ _ _
      (hs.fiber N i j) (ha.fiber N i j)) hf
  | @refine M K P Q e child ih =>
    let := S.base.injective.decidableEq
    let := e.upper.member S
    rw [Ready] at hp
    rw [Scheme.run]
    dsimp only [refineStep]
    apply charge
    split
    · exact done _
    refine bind (tabulate fun x hx y hy => cell bound S hd hi e.lower hp.1 ha hv x y
      (List.mem_product.mp hx).1 (List.mem_product.mp hy).1) fun f hf => ?_
    have ht := tabulate_exact (A.fragments e.reps) (B.fragments e.reps)
      (e.lower.cell S r t hd A B c) f (refined A B T P)
      (fun x hx y hy => e.lower.cell_exact S r t hd A B c x y f T
        (ha _ (List.mem_product.mp hx).1 _ (List.mem_product.mp hy).1)) hf
    exact gather fun _ => ih hp.2 _ _ _ ((hs.fragments e).fiber Q _ _)
      (ht.fiber Q _ _) (hv.refined A B hp.1)

end GI.LogSquared.Wide.OneSided
end
