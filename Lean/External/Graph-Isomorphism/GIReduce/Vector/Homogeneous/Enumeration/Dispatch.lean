module

public import GIReduce.Vector.Homogeneous.Enumeration.Guarded
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.DispatchPrice

@[expose] public section

/-!
# One diagonal query for a short block

The orbit scan on long blocks uses only the primitive threshold.
On shorter blocks the width itself certifies a single wreath request.
Thus no factorial number of requests enters the recursive call count.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic GI.Bound

variable {G H L : Type} [Group G] [Group H] [Group L] {d k s m n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}

abbrev amount (d a N : ℕ) := ((Scales.mk d).P * N) ^ a

structure Service (d : ℕ) (r : Rates) (a b : ℕ) where
  solve {G H : Type} [Group G] [Group H] {k s : ℕ} {R : Numbered k s G} (S : Scope R H)
    (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b) :
    Cmd R r t (Answer H)
  safe {G H L : Type} [Group G] [Group H] [Group L] {k s : ℕ} {R : Numbered k s G}
    (S : Scope R H) (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H)
    (c : Cells H x.b) (μ : G →* L) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ x.action.toPerm.ker) (hc : Compatible x.action (entries c))
    (hv : Rows (μ.ker.comap S.embed) c) : Guarded d μ (solve S t hk x c)
  exact {G H : Type} [Group G] [Group H] {k s : ℕ} {R : Numbered k s G} (S : Scope R H)
    (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)
    (f : Replies R r t) (hc : Compatible x.action (entries c)) (hv : Valid f (solve S t hk x c)) :
    Exact ((solve S t hk x c).run f) (Matches x.action (entries c))
  compact {G H : Type} [Group G] [Group H] {k s : ℕ} {R : Numbered k s G} (S : Scope R H)
    (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)
    (f : Replies R r t) : Compact s ((solve S t hk x c).run f)
  cost {G H : Type} [Group G] [Group H] {k s : ℕ} {R : Numbered k s G} (S : Scope R H)
    (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)
    (f : Replies R r t) (hsmall : k ≤ d + s) (hl : S.gens.length ≤ s ^ 2) (hs : SmallCells s c) :
    Query.Within (fun z => z.val.measure R) f (solve S t hk x c)
      ⟨amount d a (t.measure R),amount d a (t.measure R),amount d b (t.measure R)⟩

section

variable {G L : Type} [Group G] [Group L] {d k s m n : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (t : Tables.Input G) (p : Layer ρ σ)
    (a : Fin m) (c : Cells G n) (u : G)

def cap (d N : ℕ) := (imageCap 10).eval (Scales.mk d).P N

def scan (d : ℕ) :=
  Image.list (p.children a).action (Layer.stabilizerList R σ a) (cap d (t.measure R))

def block (hn : n ≤ t.rows) (hp : (p.children a).action.Primitive)
    (hg : GammaHat d L) (hf : μ.ker ≤ ρ.toPerm.ker) (hl : d < (p.children a).points.length) (h : scan R t p a d = none) :
    Block d (t.measure R) (σ.stabilizer a) where
  size := t.min_measure R
  b := (p.children a).points.length
  rows := (p.count_le _).trans (hn.trans (by have := t.header R; omega))
  action := (p.children a).action
  primitive := hp
  bounded := child_class p a hg hf
  large := hl
  order := Image.overflow _ _ h

end

variable {G L : Type} [Group G] [Group L] {d k s m n e b : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    {r : Rates} (M : Service d r e b) (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L)
    (p : Layer ρ σ) (hn : n ≤ t.rows) (hf : μ.ker ≤ ρ.toPerm.ker) (c : Cells G n)
    (a : Fin m) (hp : (p.children a).action.Primitive) (u : G)

def dispatch : Cmd R r t (Answer G) :=
  if hs : (p.children a).points.length ≤ d then p.align R a c u r t (hs.trans hk)
  else match h : scan R t p a d with
  | some l => p.listed R a c u r t (by omega) l
  | none =>
    let y := aligned p a c u
    (M.solve (y.nested (root R)) t hk (block R t p a hn hp hg hf (lt_of_not_ge hs) h)
      (y.restricted (root R))).bind fun z => .done (y.restore (root R) z)

def units (d : ℕ) :=
  p.prepare R a t + Bounded.reserve (cap d (t.measure R))
    (Layer.stabilizerList R σ a).length + (s ^ 2 + 1)

def pair (j : Fin m) : Cmd R r t (Answer G) :=
  .charge (units R t p a d * t.measure R ^ r.operation)
    (match transporter R σ a j with
    | none => .done none
    | some z => dispatch M R t hd hk hg p hn hf c a hp z.rep)

theorem dispatch_safe (hc : Compatible ρ (entries c)) (hv : Rows μ.ker c) :
    Guarded d μ (dispatch M R t hd hk hg p hn hf c a hp u) := by
  unfold dispatch
  split
  · rename_i hs
    unfold Layer.align
    split
    · exact Guarded.done _
    rename_i he
    intro f h w hw
    obtain rfl := List.mem_singleton.mp hw
    have hfit : Fits d (p.request R a c u (hs.trans hk) ((p.grid a c u).success he)).overBase :=
      ⟨hs,rfl⟩
    exact ⟨(h _ List.mem_cons_self hfit).2
      (Diagonal.request R p a c u _ _ hf hc.ternary hv),hfit⟩
  split
  · apply Guarded.pairs (by omega)
    · exact OnlyPairs.charge (OnlyPairs.bind (OnlyPairs.fill (fun _ =>
        OnlyPairs.conjunction _ _ _ _ _)) fun _ => OnlyPairs.done _)
    refine Safe.charge (Safe.post (Safe.fill fun _ => Safe.conjunction _ _ _ _ _ ?_))
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact hv _ _
  exact Guarded.post (M.safe _ _ _ _ _ μ (inside R p a c u hf) (child_fixed p a hf)
    ((aligned p a c u).compatible (root R) hc) (restricted R p a c u hc hv))

theorem pair_safe (j : Fin m) (hc : Compatible ρ (entries c)) (hv : Rows μ.ker c) :
    Guarded d μ (pair M R t hd hk hg p hn hf c a hp j) := by
  apply Guarded.charge
  split
  · exact Guarded.done _
  exact dispatch_safe _ _ _ _ _ _ _ _ _ _ _ _ _ hc hv

variable (f : Replies R r t)

theorem dispatch_exact (hc : Compatible ρ (entries c))
    (h : Valid f (dispatch M R t hd hk hg p hn hf c a hp u)) :
    Exact ((dispatch M R t hd hk hg p hn hf c a hp u).run f)
      (p.table (entries c) a (σ.act a u)) := by
  revert h
  unfold dispatch
  split
  · exact p.align_correct R a c u r t _ f hc.ternary
  rename_i hs
  split
  · rename_i l he
    have hcov := (Image.covers _ _ (Layer.stabilizerList_exact R a) he).2
    exact p.listed_exact R a c u r t _ f l hc hcov
  · rename_i he
    intro h
    let y := aligned p a c u
    rw [Query.run_bind,Query.run]
    exact y.restore_exact (root R) hc
      (M.exact _ _ _ (block R t p a hn hp hg hf (lt_of_not_ge hs) he) _ f (y.compatible _ hc)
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
  · unfold Layer.align
    split
    · exact fun _ h => by contradiction
    exact shrink_compact R _
  rename_i hs
  split
  · exact p.listed_compact R _ _ _ _ _ _ _ _
  · rename_i h
    rw [Query.run_bind,Query.run]
    exact (aligned p a c z.rep).restore_small (root R)
      (M.compact _ _ _ (block R t p a hn hp hg hf (lt_of_not_ge hs) h) _ f)

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
