module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Chain

@[expose] public section

/-!
# A concrete primitive solver after relabeling the row image

The image decomposition is computed at degree d. A temporary padding
of the presentation pays for the full solvable interval. All requests
are returned to the unpadded presentation, preserving the hidden kernel.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G H L : Type} [Group G] [Group H] [Group L] {d k s : ℕ}
    {R : Numbered k s G} {μ : G →* L}
    (r : Rates) (hd : 5 ≤ d) (S : Scope R H) (t : Tables.Input G)
    (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)

abbrev internalRates (r : Rates) (d : ℕ) := Power.rates (baseRates r d) 13

def traversal (P : Prepared (x.task S)) :
    Cmd (Power.presentation R t 13) (baseRates r d) t (Answer H) :=
  chain (x := x.task S) (x.projection S) (Power.scope S t 13) (baseRates r d) t hd hk
    P.z P.path x.action (x.fixed S) c

def setup (P : Prepared (x.task S)) :=
  P.price + t.measure R ^ (13 + r.operation) +
    t.measure (Power.presentation R t 13) ^ 2 * t.measure R ^ r.operation

def primitive : Cmd R (internalRates r d) t (Answer H) :=
  let P := prepare r (x.task S)
  .charge (setup r S t x P)
    (Power.resize R (baseRates r d) t 13 (Power.size R t 13) (traversal r hd S t hk x c P))

theorem primitive_ordinary : OnlyPairs (primitive r hd S t hk x c) := by
  apply OnlyPairs.charge
  apply OnlyPairs.resize
  exact chain_ordinary (x := x.task S) (x.projection S) (Power.scope S t 13)
    (baseRates r d) t hd hk _ _ x.action (x.fixed S) c

theorem resize_safe {R' : Numbered k s G} {α : Type}
    {e : ℕ} {h : t.measure R' ≤ (Power.polynomial e).eval (Scales.mk k).P (t.measure R)}
    {q : Cmd R' r t α} (hs : Safe μ q) :
    Safe μ (Power.resize R r t e h q) := by
  intro f hf w hw
  rw [Power.resize_requests] at hf hw
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
  exact hs (Power.induced R r t e h f) (fun z hz => hf _ (List.mem_map_of_mem hz)) _ hu

theorem primitive_safe (μ : G →* L) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ x.action.toPerm.ker)
    (hc : Compatible x.action (entries c)) (hv : Rows (μ.ker.comap S.embed) c) :
    Safe μ (primitive r hd S t hk x c) := by
  have he : μ.ker.comap S.embed ≤ (x.projection S).project.ker := by
    change _ ≤ x.action.toPerm.rangeRestrict.ker
    rw [x.action.toPerm.ker_rangeRestrict]
    exact hf
  apply Safe.charge
  apply resize_safe
  exact chain_safe (x := x.task S) (x.projection S) (Power.scope S t 13)
    (baseRates r d) t hd hk _ _ μ hi he x.action (x.fixed S) c hc hv

variable (f : Replies R (internalRates r d) t)

theorem primitive_exact (hc : Compatible x.action (entries c))
    (hv : Valid f (primitive r hd S t hk x c)) :
    Exact ((primitive r hd S t hk x c).run f) (Matches x.action (entries c)) := by
  rw [Valid,primitive,Query.requests] at hv
  rw [primitive,Query.run,Power.resize_run]
  exact chain_sound (x := x.task S) (x.projection S) (Power.scope S t 13)
    (baseRates r d) t hd hk _ _ _ x.action (x.fixed S) c hc
      (Power.resize_valid _ _ _ _ _ _ _ hv)

theorem primitive_compact : Compact s ((primitive r hd S t hk x c).run f) := by
  rw [primitive,Query.run,Power.resize_run]
  exact chain_compact (x := x.task S) (x.projection S) (Power.scope S t 13)
    (baseRates r d) t hd hk _ _ _ x.action (x.fixed S) c

end GI.Vector.Homogeneous.Terminal.Row
