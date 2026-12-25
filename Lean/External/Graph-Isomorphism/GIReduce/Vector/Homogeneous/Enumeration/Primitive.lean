module

public import GIReduce.Vector.Homogeneous.Enumeration.Prepare

@[expose] public section

/-!
# The mixed primitive procedure on a cover

Only the primitive image has bounded composition factors. All input
and output cells stay on the original group, including after resizing
the temporary generator list.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G H L : Type} [Group G] [Group H] [Group L] {d k s a : ℕ}
    {R : Numbered k s G} {μ : G →* L}
    (r : Rates) (hd : 5 ≤ d) (aut : GI.Simple.ExceptionalAut.{0} d a) (S : Scope R H) (t : Tables.Input G)
    (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)

abbrev internalRates (r : Rates) (a : ℕ) := Power.rates (Prefix.baseRates r a) 13

def traversal (P : Prepared (x.task S) a) :
    Cmd (Power.presentation R t 13) (Prefix.baseRates r a) t (Answer H) :=
  chain (x := x.task S) (x.projection S) (Power.scope S t 13) (Prefix.baseRates r a) t hd hk aut
    P.z P.path x.action (x.fixed S) c

def setup (P : Prepared (x.task S) a) :=
  P.price + t.measure R ^ (13 + r.operation) +
    t.measure (Power.presentation R t 13) ^ 2 * t.measure R ^ r.operation

def primitive : Cmd R (internalRates r a) t (Answer H) :=
  let P := prepare r hd aut (x.task S)
  .charge (setup r S t x P)
    (Power.resize R (Prefix.baseRates r a) t 13 (Power.size R t 13) (traversal r hd aut S t hk x c P))

theorem resize_safe {R' : Numbered k s G} {α : Type}
    {e : ℕ} {h : t.measure R' ≤ (Power.polynomial e).eval (Scales.mk k).P (t.measure R)}
    {q : Cmd R' r t α} (hs : Guarded d μ q) :
    Guarded d μ (Power.resize R r t e h q) := by
  intro f hf w hw
  rw [Power.resize_requests] at hf hw
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
  exact hs (Power.induced R r t e h f) (fun z hz => hf _ (List.mem_map_of_mem hz)) _ hu

theorem primitive_safe (μ : G →* L) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ x.action.toPerm.ker)
    (hc : Compatible x.action (entries c)) (hv : Rows (μ.ker.comap S.embed) c) :
    Guarded d μ (primitive r hd aut S t hk x c) := by
  have he : μ.ker.comap S.embed ≤ (x.projection S).project.ker := by
    change _ ≤ x.action.toPerm.rangeRestrict.ker
    rw [x.action.toPerm.ker_rangeRestrict]
    exact hf
  apply Guarded.charge
  apply resize_safe
  exact chain_safe (x := x.task S) (x.projection S) (Power.scope S t 13)
    (Prefix.baseRates r a) t hd hk aut _ _ μ hi he x.action (x.fixed S) c hc hv

variable (f : Replies R (internalRates r a) t)

theorem primitive_exact (hc : Compatible x.action (entries c))
    (hv : Valid f (primitive r hd aut S t hk x c)) :
    Exact ((primitive r hd aut S t hk x c).run f) (Matches x.action (entries c)) := by
  rw [Valid,primitive,Query.requests] at hv
  rw [primitive,Query.run,Power.resize_run]
  exact chain_sound (x := x.task S) (x.projection S) (Power.scope S t 13)
    (Prefix.baseRates r a) t hd hk aut _ _ _ x.action (x.fixed S) c hc
      (Power.resize_valid _ _ _ _ _ _ _ hv)

theorem primitive_compact : Compact s ((primitive r hd aut S t hk x c).run f) := by
  rw [primitive,Query.run,Power.resize_run]
  exact chain_compact (x := x.task S) (x.projection S) (Power.scope S t 13)
    (Prefix.baseRates r a) t hd hk aut _ _ _ x.action (x.fixed S) c

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
