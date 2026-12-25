module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Prepare

@[expose] public section

/-!
# A pair algorithm for all primitive layers

A capped list supplies all permutations on a small image. On overflow
the primitive row image is passed to the large-image solver. All
generators remain in the original request coordinates.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d k s m n e b : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    {r : Rates} (M : Service d r e b) (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L)
    (p : Layer ρ σ) (hn : n ≤ t.rows) (hf : μ.ker ≤ ρ.toPerm.ker) (c : Cells G n)
    (a : Fin m) (hp : (p.children a).action.Primitive) (u : G)

def dispatch : Cmd R r t (Answer G) :=
  match h : scan R t p a d with
  | some l => p.listed R a c u r t (by omega) l
  | none =>
    let y := aligned p a c u
    (M.solve (y.nested (root R)) t hk (block R t p a hn hp hg hf h)
      (y.restricted (root R))).bind fun z => .done (y.restore (root R) z)

def units (d : ℕ) :=
  p.prepare R a t + Bounded.reserve (cap d (t.measure R))
    (Layer.stabilizerList R σ a).length + (s ^ 2 + 1)

def pair (j : Fin m) : Cmd R r t (Answer G) :=
  .charge (units R t p a d * t.measure R ^ r.operation)
    (match transporter R σ a j with
    | none => .done none
    | some z => dispatch M R t hd hk hg p hn hf c a hp z.rep)

theorem dispatch_ordinary : OnlyPairs (dispatch M R t hd hk hg p hn hf c a hp u) := by
  unfold dispatch
  split
  · exact OnlyPairs.charge (OnlyPairs.bind (OnlyPairs.fill (fun _ =>
      OnlyPairs.conjunction _ _ _ _ _)) fun _ => OnlyPairs.done _)
  exact OnlyPairs.bind (M.ordinary _ _ _ _ _) fun _ => OnlyPairs.done _

theorem pair_ordinary (j : Fin m) : OnlyPairs (pair M R t hd hk hg p hn hf c a hp j) := by
  apply OnlyPairs.charge
  split
  · exact OnlyPairs.done _
  exact dispatch_ordinary _ _ _ _ _ _ _ _ _ _ _ _ _

theorem dispatch_safe (hc : Compatible ρ (entries c)) (hv : Rows μ.ker c) :
    Safe μ (dispatch M R t hd hk hg p hn hf c a hp u) := by
  unfold dispatch
  split
  · refine Safe.charge (Safe.post (Safe.fill fun _ => Safe.conjunction _ _ _ _ _ ?_))
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact hv _ _
  exact Safe.post (M.safe _ _ _ _ _ μ (inside R p a c u hf) (child_fixed p a hf)
    ((aligned p a c u).compatible (root R) hc) (restricted R p a c u hc hv))

theorem pair_safe (j : Fin m) (hc : Compatible ρ (entries c)) (hv : Rows μ.ker c) :
    Safe μ (pair M R t hd hk hg p hn hf c a hp j) := by
  apply Safe.charge
  split
  · exact Safe.done _
  exact dispatch_safe _ _ _ _ _ _ _ _ _ _ _ _ _ hc hv

variable (f : Replies R r t)

theorem dispatch_exact (hc : Compatible ρ (entries c))
    (h : Valid f (dispatch M R t hd hk hg p hn hf c a hp u)) :
    Exact ((dispatch M R t hd hk hg p hn hf c a hp u).run f)
      (p.table (entries c) a (σ.act a u)) := by
  revert h
  unfold dispatch
  split
  · rename_i l he
    have hcov := (Image.covers _ _ (Layer.stabilizerList_exact R a) he).2
    exact p.listed_exact R a c u r t _ f l hc hcov
  · rename_i he
    intro h
    let y := aligned p a c u
    rw [Query.run_bind,Query.run]
    exact y.restore_exact (root R) hc
      (M.exact _ _ _ (block R t p a hn hp hg hf he) _ f (y.compatible _ hc)
        ((valid_done f _ _).mp h))

theorem pair_exact (j : Fin m) (hc : Compatible ρ (entries c))
    (h : Valid f (pair M R t hd hk hg p hn hf c a hp j)) :
    Exact ((pair M R t hd hk hg p hn hf c a hp j).run f) (p.table (entries c) a j) := by
  revert h
  unfold pair
  split
  · exact fun _ => (p.unreachable R a j c ‹_›).symm
  · rename_i z hz
    intro h
    have he := dispatch_exact M R t hd hk hg p hn hf c a hp z.rep f hc h
    rw [Layer.moves R a j hz] at he
    exact he

theorem pair_compact (j : Fin m) :
    Compact s ((pair M R t hd hk hg p hn hf c a hp j).run f) := by
  unfold pair
  split
  · exact fun _ h => by contradiction
  rename_i z _
  rw [Query.run]
  unfold dispatch
  split
  · exact p.listed_compact R _ _ _ _ _ _ _ _
  · rename_i h
    rw [Query.run_bind,Query.run]
    exact (aligned p a c z.rep).restore_small (root R)
      (M.compact _ _ _ (block R t p a hn hp hg hf h) _ f)

end GI.Vector.Homogeneous.Terminal.Row
