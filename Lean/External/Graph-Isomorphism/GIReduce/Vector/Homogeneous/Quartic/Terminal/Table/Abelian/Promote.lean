module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Provider
public import GIReduce.Bound.Inflation.Direct
public import GIReduce.Bound.Pass.Requests

@[expose] public section

/-!
# Bounding the class label on a permutation presentation

A faithful action on s points lets the provider work at label d+s.
Every request already carries a bound at the true degree d for both
its block count and its auxiliary group. It can therefore be sent at
any label k above d with exactly the same data and projected reply.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables

abbrev BoundedProvider (r : Rates) (d : ℕ) :=
  ∀ {G L : Type} [Group G] [Group L] {k s n : ℕ} (R : Numbered k s G)
    (μ : G →* L) (t : Tables.Input G), 5 ≤ d → d ≤ k → k ≤ d+s → GammaHat d L →
      Visible μ t → t.measure R ≤ n → Match r d n R μ t

namespace Relabel

variable {G L α : Type} [Group G] [Group L] {d k K s n : ℕ} {r : Rates} {μ : G →* L}

def presentation (d : ℕ) (R : Numbered k s G) : Numbered (d+s) s G where
  action := R.action
  injective := R.injective
  gens := R.gens
  generated := R.generated
  classBound := GammaHat.of_injective R.action R.injective
    (GammaHat.perm (by rw [Fintype.card_fin]; exact Nat.le_add_left _ _))

variable (hk : d ≤ k)

def question (w : Tables.Question K G) (h : Small d w) : Tables.Question k G where
  extra := ⟨w.extra.degree, w.extra.group, h.extra.increase hk, w.extra.gens, w.extra.generated⟩
  problem := ⟨w.problem.q, w.problem.positive, h.blocks.trans hk, w.problem.left, w.problem.right⟩

def call (w : Call d r n G K) : Call d r n G k where
  val := question hk w.val w.small
  small := ⟨w.small.blocks, w.small.extra⟩
  degree := w.degree

theorem measure (R : Numbered k s G) (w : Call d r n G (d+s)) :
    (call hk w).val.measure R = w.val.measure (presentation d R) := rfl

theorem projected_iff (w : Call d r n G K) (z : w.val.Reply) :
    Projected s μ (call hk w).val z ↔ Projected s μ w.val z := Iff.rfl

theorem pair (w : Tables.Question K G) (hw : Small d w) (hK : 1 ≤ K) (h : 1 ≤ k)
    (a b : GeneratorCoset G) (e : w = (Pair.request hK a b).overBase) :
    question hk w hw = (Pair.request h a b).overBase := by
  subst w
  rfl

variable (q : Dialogue d r n G K α) (f : ∀ w : Call d r n G k, w.val.Reply)

def apply : Dialogue d r n G k α := Query.reindex (call hk) q

theorem result : (apply hk q).run f = q.run (fun w => f (call hk w)) :=
  Query.reindex_run (call hk) f q

theorem requests :
    (apply hk q).requests f = (q.requests (fun w => f (call hk w))).map (call hk) :=
  Query.reindex_requests (call hk) f q

theorem cost :
    (apply hk q).localCost f = q.localCost (fun w => f (call hk w)) :=
  Query.reindex_cost (call hk) f q

theorem single (hd : 1 ≤ d) (hs : Singles q) : Singles (apply hk q) := by
  intro g w hw
  rw [requests] at hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hK,a,b,e⟩ := hs _ v hv
  exact ⟨hd.trans hk,a,b,pair hk v.val v.small hK _ a b e⟩

theorem valid {good : α → Prop} (hq : Sound (fun w => Projected s μ w.val) q good) :
    Sound (fun w => Projected s μ w.val) (apply hk q) good := by
  intro g hg
  rw [result]
  rw [requests] at hg
  apply hq
  intro w hw
  exact (projected_iff hk w _).mp (hg _ (List.mem_map_of_mem (f := call hk) hw))

theorem priced (R : Numbered k s G) (p : Dialogue d r n G (d+s) α)
    (hp : Priced (presentation d R) p) : Priced R (apply hk p) := by
  intro g
  apply Query.reindex_within
  exact hp _

end Relabel

def promote {r : Rates} {d : ℕ} (A : BoundedProvider r d) : MatchProvider r d := by
  intro G L _ _ k s n R μ t hd hk hg hv hn
  let M := A (Relabel.presentation d R) μ t hd (Nat.le_add_right _ _) le_rfl hg hv hn
  exact ⟨Relabel.apply hk M.body, Relabel.valid hk M.body M.valid,
    Relabel.priced hk R M.body M.priced, Relabel.single hk M.body (by omega) M.single⟩

end GI.Vector.Homogeneous.Terminal
