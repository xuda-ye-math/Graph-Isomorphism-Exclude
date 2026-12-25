module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Labels.Preservation
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Labels.Transitions

@[expose] public section

/-!
# Passing projected safety through a sparse label plan

Each recursive step first proves safety of its rectangular subtable.
Its ordinary correctness theorem then supplies agreement with the
mathematical table on all cells visited by the continuation.
-/

namespace GI.Vector.Homogeneous.Terminal.Safe

open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G H L I J : Type} [Group G] [Group H] [Group L] {s d : ℕ}
    {R : Numbered d s G} {M K : Subgroup H} {μ : G →* L}
    [DecidableEq I] [DecidableEq J]

theorem plan (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (hi : μ.ker ≤ S.embed.range) (D : Scheme H M K) (hl : AllListed d D)
    (hp : Preserved (μ.ker.comap S.embed) D)
    (A : Side H I) (B : Side H J) (c : Label.Grid H I J) {T : I → J → Set H}
    (hs : Label.Sound M K A B T) (ha : Agrees A B c T) (hv : Complete (μ.ker.comap S.embed) T) :
    Safe μ (D.run S r t hd A B c) := by
  induction D generalizing I J with
  | point p => exact point S r t hd hi p hl hp A B c hs ha hv
  | @group M N K n hn low high il ih =>
    let := n.member S
    rw [AllListed] at hl
    rw [Preserved] at hp
    rw [Scheme.run]
    unfold groupStep
    refine charge (bind (tabulate fun i _ j _ =>
      il hl.1 hp.1 _ _ _ (hs.fiber N i j) (ha.fiber N i j) hv) fun f hf => ?_)
    refine ih hl.2 hp.2 _ _ _ (hs.groups hn) ?_ (hv.grouped A B N)
    exact tabulate_exact _ _ _ f _ (fun i _ j _ => low.correct S r t hd f _ _ _ _
      (hs.fiber N i j) (ha.fiber N i j)) hf
  | @refine M K P Q e child ih =>
    let := S.base.injective.decidableEq
    let := e.upper.member S
    rw [AllListed] at hl
    rw [Preserved] at hp
    rw [Scheme.run]
    dsimp only [refineStep]
    apply charge
    split
    · exact done _
    refine bind (tabulate fun x hx y hy => cell S hd hi e.lower hp.1 ha hv x y
      (List.mem_product.mp hx).1 (List.mem_product.mp hy).1) fun f hf => ?_
    have ht := tabulate_exact (A.fragments e.reps) (B.fragments e.reps)
      (e.lower.cell S r t hd A B c) f (refined A B T P)
      (fun x hx y hy => e.lower.cell_exact S r t hd A B c x y f T
        (ha _ (List.mem_product.mp hx).1 _ (List.mem_product.mp hy).1)) hf
    exact gather fun _ => ih hl hp.2 _ _ _ ((hs.fragments e).fiber Q _ _)
      (ht.fiber Q _ _) (hv.refined A B hp.1)

end GI.Vector.Homogeneous.Terminal.Safe
