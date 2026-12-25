module

public import GIReduce.Table.Primitive.Service

@[expose] public section

/-!
# Selecting the block algorithm

Short blocks use one independent wreath question. Larger blocks try
the permutation image, with a capped search whose failure proves the
remaining order hypothesis. The aligned primitive service is reached
only after both tests fail. All branches keep the same original base.
-/

namespace GI.Tables.Layer

open GI.Faithful

variable {G : Type} [Group G] {n m d s k : ℕ} {r : Rates}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a b : Fin m)
    (c : Cells G n) (u : G) (t : Tables.Input G)
    (hd : 1 ≤ d) (hn : n ≤ t.rows)
    (hp : (p.children a).action.Primitive)
    (hl : ¬ (p.children a).points.length ≤ d)
    (M : PrimitiveService r d k)

def scan (k : ℕ) :=
  Image.list (p.children a).action (stabilizerList R σ a) (limit R t k)

def residual (h : p.scan R a t k = none) : Residual R t k :=
  ⟨n, m, ρ, σ, p, hn, a, hp, Nat.lt_of_not_ge hl, Image.overflow _ _ h, c, u⟩

def dispatch : One.Dialogue r R t :=
  match h : p.scan R a t k with
  | some l => p.listed R a c u r t hd l
  | none => (M.expand R t (p.residual R a c u t hn hp hl h)).bind fun z => .done (shrink R z)

def units (k : ℕ) :=
  p.prepare R a t + Bounded.reserve (limit R t k) (stabilizerList R σ a).length + (s ^ 2 + 1)

def resolve : One.Dialogue r R t :=
  if hs : (p.children a).points.length ≤ d then p.expand R a b c r t hs
  else .charge (p.units R a t k * t.measure R ^ r.operation)
    (match transporter R σ a b with
    | none => .done none
    | some z => p.dispatch R a c z.rep t hd hn hp hs M)

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem dispatch_exact (hm : M.Correct) (hc : Compatible ρ (entries c))
    (hs : SmallCells s c) (h : Orbit.Valid f (p.dispatch R a c u t hd hn hp hl M)) :
    Exact ((p.dispatch R a c u t hd hn hp hl M).run f) (p.table (entries c) a (σ.act a u)) := by
  revert h
  unfold dispatch
  split
  · rename_i l he
    have hcov := (Image.covers _ _ (stabilizerList_exact R a) he).2
    exact p.listed_exact R a c u r t hd f l hc hcov
  · rename_i he
    intro h
    rw [Orbit.Valid, Query.requests_bind, Query.requests, List.append_nil] at h
    rw [Query.run_bind, Query.run, Exact, shrink_exact]
    exact (hm R t (p.residual R a c u t hn hp hl he) f ⟨hc, hs⟩ h).1

theorem resolve_exact (hm : M.Correct) (hc : Compatible ρ (entries c))
    (hs : SmallCells s c) (h : Orbit.Valid f (p.resolve R a b c t hd hn hp M)) :
    Exact ((p.resolve R a b c t hd hn hp M).run f) (p.table (entries c) a b) := by
  revert h
  unfold resolve
  split
  · exact p.correct R a b c r t _ f hc.ternary
  rename_i hl
  split
  · exact fun _ => (p.unreachable R a b c ‹_›).symm
  · rename_i z hz
    intro h
    have he := p.dispatch_exact R a c z.rep t hd hn hp hl M f hm hc hs h
    rw [moves R a b hz] at he
    exact he

theorem resolve_compact : Compact s ((p.resolve R a b c t hd hn hp M).run f) := by
  unfold resolve
  split
  · exact p.compact R _ _ _ _ _ _ _
  split
  · exact fun _ h => by contradiction
  unfold dispatch
  split
  · exact p.listed_compact R _ _ _ _ _ _ _ _
  · rw [Query.run, Query.run_bind, Query.run]
    exact shrink_compact R _

end GI.Tables.Layer
