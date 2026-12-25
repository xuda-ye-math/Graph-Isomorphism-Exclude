module

public import GIReduce.Table.Label.Marked
public import GIReduce.Table.Label.LocalDP

@[expose] public section

/-!
# Matching a pair of clusters

The parent action supplies an alignment or rejects the pair. A short
cluster needs a single short wreath request. Otherwise compare the
image order obtained by sifting with the number of point subsets.
Use an explicit permutation list or a cached subset table accordingly.
-/

namespace GI.Tables.Label.Point

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    {M K : Subgroup H} (p : Point M K) (c : Cells H p.size) (a b : Fin p.clusters)

abbrev children := p.layer.children a
abbrev base := (Scope.stabilizer S.base p.outer a).base

def lifts := Image.all (p.children a).action (p.base S a).gens (p.base S a).generated

theorem lifts_cover : Image.Covers (p.children a).action (p.lifts S a) :=
  Image.all_cover _ _ _

theorem lifts_count : (p.lifts S a).length = Nat.card (p.children a).action.toPerm.range :=
  Image.all_length _ _ _

def scanUnits :=
  let b := p.base S a
  p.clusters * (2 * S.base.gens.length) + (p.size + 1) * (s ^ 2 + 1) +
    Bounded.reserve (Image.order (p.children a).action b.gens) b.gens.length

def localOrder := Image.order (p.children a).action (p.base S a).gens

theorem order_exact : p.localOrder S a = Nat.card (p.children a).action.toPerm.range :=
  Image.order_exact _ _ (p.base S a).generated

def aligned (u : H) : Aligned H := ⟨p.size,p.clusters,p.action,p.outer,p.layer,a,u,c⟩

def localMatch (u : H) : Cmd R r t (Answer H) :=
  if hs : (p.children a).points.length ≤ d then S.short r t p.layer a c u hs
  else if p.localOrder S a ≤ 2 ^ (p.children a).points.length then
    .charge (p.scanUnits S a * t.measure R ^ r.operation)
      (S.listed r t hd p.layer a c u (p.lifts S a))
  else (p.aligned c a u).subsets S r t hd

def alignmentUnits (s : ℕ) := (p.clusters + 1) * (2 * s ^ 2 + 1) +
  (p.size + 1) ^ 3 * (s ^ 2 + 1)

def pair : Cmd R r t (Answer H) :=
  .charge (p.alignmentUnits s * t.measure R ^ r.operation)
    (match transporter S.base p.outer a b with
    | none => .done none
    | some z => p.localMatch S r t hd c a z.rep)

def clusterTable : Cmd R r t (Cells H p.clusters) :=
  matrix (p.pair S r t hd c)

variable (f : Replies R r t)

theorem local_exact (u : H) (hc : Compatible p.action (entries c))
    (h : Valid f (p.localMatch S r t hd c a u)) :
    Exact ((p.localMatch S r t hd c a u).run f)
      (p.layer.table (entries c) a (p.outer.act a u)) := by
  revert h
  unfold localMatch
  split
  · exact S.short_exact r t p.layer a c u _ f hc.ternary
  split
  · intro h
    rw [Valid,Query.requests] at h
    rw [Query.run]
    exact S.listed_exact r t hd p.layer a c u _ f hc (p.lifts_cover S a) h
  · exact (p.aligned c a u).subsets_exact S r t hd f hc

theorem pair_exact (hc : Compatible p.action (entries c))
    (h : Valid f (p.pair S r t hd c a b)) :
    Exact ((p.pair S r t hd c a b).run f) (p.layer.table (entries c) a b) := by
  rw [Valid,pair,Query.requests] at h
  rw [pair,Query.run]
  revert h
  split
  · exact fun _ => (p.layer.unreachable S.base a b c ‹_›).symm
  · rename_i z hz
    intro h
    have he := p.local_exact S r t hd c a f z.rep hc h
    rw [Layer.moves S.base a b hz] at he
    exact he

theorem cluster_exact (hc : Compatible p.action (entries c))
    (h : Valid f (p.clusterTable S r t hd c)) :
    entries ((p.clusterTable S r t hd c).run f) = p.layer.table (entries c) :=
  matrix_exact _ _ _ (fun i j => p.pair_exact S r t hd c i j f hc) h

theorem pair_small : Compact s ((p.pair S r t hd c a b).run f) := by
  rw [pair,Query.run]
  split
  · exact fun _ h => by contradiction
  unfold localMatch
  split
  · exact S.short_compact _ _ _ _ _ _ _ _
  split
  · rw [Query.run]
    exact S.listed_compact _ _ _ _ _ _ _ _ _
  · exact Aligned.subsets_small _ _ _ _ _ _

theorem cluster_small : SmallCells s ((p.clusterTable S r t hd c).run f) :=
  matrix_compact _ _ (fun i j => p.pair_small S r t hd c i j f)

end GI.Tables.Label.Point
