module

public import GIReduce.Table.Fixed.Joint.Section

@[expose] public section

/-!
# Group-only label construction for a large merge

The constructor sees the group data of the section and the packet
size. If it supplies labels with a permitted auxiliary degree, the
joint-image algorithm solves this merge. Unavailable labels and
oversized auxiliary actions have an unrestricted exact fallback.
A polynomial guarantee is proved separately on short powers.
-/

namespace GI.Tables.Fixed.Joint

open GI.Faithful GI.Bound GI.Tables.Label

variable {G H : Type} [Group G] [Group H] {s d k : ℕ}
    {R : Numbered d s G} (S : Scope R H) (t : Tables.Input G) (x : Job s H)

structure Section.Wide (x : Section d s H) (N k : ℕ) : Prop where
  long : d < x.degree
  order : (imageCap k).eval (Scales.mk d).P N < Nat.card x.action.toPerm.range

structure Builder (d k : ℕ) where
  build {H : Type} [Group H] {s : ℕ} (x : Section d s H) (N : ℕ) (hw : x.Wide N k) :
    Option x.Labels × ℕ

namespace Builder

variable (D : Builder d k) (r : Rates)

def Ready :=
  ∀ {H : Type} [Group H] {s : ℕ} (x : Section d s H) (N : ℕ) (hw : x.Wide N k),
    16 ≤ N → s + 1 ≤ N → x.n ≤ N ^ 4 → Factor.ShortPower x.B x.U N →
    ∃ z, (D.build x N hw).1 = some z ∧
      z.n ≤ r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 N + 1) ∧
      allowance z.m z.width ≤ r.localPrice.work.eval (Scales.mk d).P N ∧
      (D.build x N hw).2 ≤ r.localPrice.work.eval (Scales.mk d).P N

def aligned : Aligned H := ⟨x.n,x.layer.count,x.source,x.layer.action,x.p,x.a,x.u,x.c⟩

variable (hd : 1 ≤ d) (z : (Section.ofJob S x).Labels)

def merge (h : Fits R z.extra r t) : Cmd R r t (Answer H) :=
  (z.solve ((aligned x).nested S) r t hd h ((aligned x).restricted S)).bind fun b =>
    .done ((aligned x).restore S b)

def select (a : Option (Section.ofJob S x).Labels) : Cmd R r t (Answer H) :=
  match a with
  | none => x.listing S t hd r
  | some y =>
    if h : y.n ≤ r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 (t.measure R) + 1) then
      merge S t x r hd y h
    else x.listing S t hd r

def setup (s n : ℕ) := (n + 1) ^ 3 * (s + 1) ^ 4

variable (hw : x.Wide (R := R) t k)

include hw in
theorem wide : (Section.ofJob S x).Wide (t.measure R) k := ⟨hw.long,hw.order⟩

def execute : Cmd R r t (Answer H) :=
  let w := D.build (Section.ofJob S x) (t.measure R) (wide S t x hw)
  .charge (w.2 + setup s x.n * t.measure R ^ r.operation) (select S t x r hd w.1)

variable (f : Replies R r t) (hc : Compatible x.source (entries x.c))

include hc in
theorem merge_exact (h : Fits R z.extra r t) (hv : Valid f (merge S t x r hd z h)) :
    Exact ((merge S t x r hd z h).run f) x.solutions := by
  rw [merge,valid_done] at hv
  rw [merge,Query.run_bind,Query.run]
  exact (aligned x).restore_exact S hc (z.solve_exact _ r t hd h _ f
    (Section.ofJob S x).transitive ((aligned x).compatible S hc) hv)

include hc in
theorem select_exact (a : Option (Section.ofJob S x).Labels)
    (hv : Valid f (select S t x r hd a)) :
    Exact ((select S t x r hd a).run f) x.solutions := by
  cases a with
  | none => exact x.listing_exact S t hd f hc hv
  | some y =>
    rw [select] at hv ⊢
    split at hv
    · rename_i h
      rw [dite_eq_left h]
      exact merge_exact S t x r hd y f hc h hv
    · rename_i h
      rw [dite_eq_right h]
      exact x.listing_exact S t hd f hc hv

include hc in
theorem execute_exact (hv : Valid f (execute S t x D r hd hw)) :
    Exact ((execute S t x D r hd hw).run f) x.solutions :=
  select_exact S t x r hd f hc _ hv

end Builder

end GI.Tables.Fixed.Joint
