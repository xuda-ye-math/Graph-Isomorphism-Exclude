module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.DispatchPrice

@[expose] public section

/-!
# Evaluating an orbit hierarchy through full cells

Each level uses only the immediately lower cells. Along a valid trace
their ordinary semantic description proves that the next matrix is
again made of complete fibers.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d k s m n e b : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    {r : Rates} (M : Service d r e b) (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L)
    (p : Layer ρ σ) (hn : n ≤ t.rows) (hf : μ.ker ≤ ρ.toPerm.ker) (c : Cells G n)
    (a : Fin m) (hp : (p.children a).action.Primitive) (u : G)

def hierarchy : {n : ℕ} → {ρ : RightAction G (Fin n)} → Hierarchy ρ →
    n ≤ t.rows → μ.ker ≤ ρ.toPerm.ker → Cells G n → Cmd R r t (Answer G)
  | _, _, .single _, _, _, c => .charge (t.measure R ^ r.operation) (.done (c 0 0))
  | _, _, .layer p hp _ up, hn, hf, c =>
    (matrix fun i => pair M R t hd hk hg p hn hf c i (hp i)).bind
      (hierarchy up (p.parent_count.trans hn) (parent_fixed p hf))

variable (T : Hierarchy ρ) (f : Replies R r t)

theorem hierarchy_ordinary : OnlyPairs (hierarchy M R t hd hk hg T hn hf c) := by
  induction T with
  | single => exact OnlyPairs.charge (OnlyPairs.done _)
  | layer p hp _ up ih =>
    rw [hierarchy]
    exact OnlyPairs.bind (OnlyPairs.matrix fun i j => pair_ordinary _ _ _ _ _ _ _ _ _ _ _ _ j)
      fun _ => ih _ _ _

theorem hierarchy_compact (hs : SmallCells s c) :
    Compact s ((hierarchy M R t hd hk hg T hn hf c).run f) := by
  induction T with
  | single => exact hs _ _
  | layer p hp _ up ih =>
    rw [hierarchy,Query.run_bind]
    exact ih _ _ _ (matrix_compact _ f fun i j => pair_compact _ _ _ _ _ _ _ _ _ _ _ _ _ j)

theorem hierarchy_exact (hc : Compatible ρ (entries c))
    (h : Valid f (hierarchy M R t hd hk hg T hn hf c)) :
    Exact ((hierarchy M R t hd hk hg T hn hf c).run f) (Matches ρ (entries c)) := by
  induction T with
  | single ρ =>
    change entries c 0 0 = _
    ext g
    constructor
    · intro hg i
      rw [Subsingleton.elim (ρ.act i g) 0,Subsingleton.elim i 0]
      exact hg
    · intro hg
      have hi := hg 0
      rw [Subsingleton.elim (ρ.act 0 g) 0] at hi
      exact hi
  | layer p hp _ up ih =>
    rw [hierarchy,valid_bind] at h
    have he := matrix_exact _ f (p.table (entries c))
      (fun i j => pair_exact M R t hd hk hg p hn hf c i (hp i) f j hc) h.1
    have hh := ih _ _ _ (he.symm ▸ p.compatible hc) h.2
    rw [Exact,he,p.solutions] at hh
    rw [hierarchy,Query.run_bind]
    exact hh

theorem hierarchy_safe (hc : Compatible ρ (entries c)) (hv : Rows μ.ker c) :
    Safe μ (hierarchy M R t hd hk hg T hn hf c) := by
  induction T with
  | single => exact Safe.charge (Safe.done _)
  | layer p hp _ up ih =>
    rw [hierarchy]
    refine Safe.bind (Safe.matrix fun i j => pair_safe M R t hd hk hg p hn hf c i (hp i)
      j hc hv) fun f h => ?_
    have he := matrix_exact _ f (p.table (entries c))
      (fun i j => pair_exact M R t hd hk hg p hn hf c i (hp i) f j hc) h
    apply ih _ _ _ (he.symm ▸ p.compatible hc)
    rw [Rows,he]
    exact hv.layer p hf

theorem hierarchy_cost (hsmall : k ≤ d + s) (hs : SmallCells s c) :
    let w := W r d e b (t.measure R)
    Query.Within (fun q => q.val.measure R) f (hierarchy M R t hd hk hg T hn hf c)
      ⟨T.visits * w ^ 20,T.visits * w ^ 2,w ^ 13⟩ := by
  induction T with
  | single =>
    dsimp only
    rw [hierarchy,Hierarchy.visits,Nat.one_mul]
    refine ⟨?_,Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h)⟩
    simp only [Query.localCost,Nat.add_zero]
    have h := scale R t r d e b
    exact Size.up h.two (Size.one h.operation) (by decide)
  | layer p hp _ up ih =>
    have he := matrix_within _ f
      (fun i j => pair_cost M R t hd hk hg p hn hf c i (hp i) f hsmall hs j)
    have hu := ih (p.parent_count.trans hn) (parent_fixed p hf) _
      (matrix_compact _ f fun i j => pair_compact M R t hd hk hg p hn hf c i (hp i) f j)
    dsimp only
    rw [hierarchy,Hierarchy.visits,Nat.add_mul,Nat.add_mul]
    exact Charges.bind (k := hierarchy M R t hd hk hg up (p.parent_count.trans hn)
      (parent_fixed p hf)) he hu

end GI.Vector.Homogeneous.Terminal.Row
