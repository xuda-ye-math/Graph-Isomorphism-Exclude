module

public import GIReduce.Bound.Ordinary.Elementary.Perfect
public import GIReduce.Bound.Ordinary.Elementary.Ledger
public import GIReduce.Bound.Ordinary.TopPrincipal.Request

@[expose] public section

/-!
# Simple affine transport on an available permutation group

The nonprincipal branch uses a full table on the actual group.
The only vector subroutine takes two nonzero vectors on the same
simple module. There is no bound on the logarithm of its order.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Available

open GI.Bound GI.Tables GI.Vector.Affine.Job

variable {d p a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {c : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support c r extent j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (A : N.VectorPair → Query (fun u : F.Request c => u.val.Reply) N.Raw)
    (x : GI.Vector.Affine.Job N)

variable [method : Seed.Policy d]

def decideCase (o : x.Screen (cap j hd)) : Query (fun u : F.Request c => u.val.Reply) N.Raw :=
  match o.out with
  | .inl z => .done z.answer
  | .inr (.linear v hv,hl) =>
    let m := hl.down.moving cap_pos v hv
    A ⟨v,x.target+v,m.1,m.2⟩
  | .inr (.perfect w hn,_) => perfect hg hz ht H T h hs hn w

def scanFee (o : x.Screen (cap j hd)) :=
  N.orbitFee (scanAllowance j hd) + N.originFee + (o.rounds + o.sections)

def simple : Query (fun u : F.Request c => u.val.Reply) N.Raw :=
  let o := x.screen (cap j hd) hs
  .charge (scanFee x o) (decideCase hg hz ht H T h hs A x o)

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem simple_good (hT : T.Correct) (hp : T.Priced)
    (hA : ∀ v, (∀ u ∈ (A v).requests f, u.val.Good (f u)) → v.Good ((A v).run f))
    (hf : ∀ u ∈ (simple hg hz ht H T h hs A x).requests f, u.val.Good (f u)) :
    x.Good ((simple hg hz ht H T h hs A x).run f) := by
  simp only [simple,Query.requests,Query.run,decideCase] at hf ⊢
  generalize (x.screen (cap j hd) hs).out = t at hf ⊢
  cases t with
  | inl z => exact ⟨z.correct,z.short⟩
  | inr t =>
    obtain ⟨z,hl⟩ := t
    cases z with
    | linear v hv =>
      obtain ⟨h₁,h₂⟩ := hl.down.moving cap_pos v hv
      have hc := hA ⟨v,x.target+v,h₁,h₂⟩ hf
      exact ⟨hc.1.trans (x.linear_fiber hv).symm,hc.2⟩
    | perfect w hn => exact perfect_good _ _ _ _ _ _ _ _ _ _ hT hp hf

include hz in
omit [DecidableEq P] method in
theorem scan_price (o : x.Screen (cap j hd)) :
    scanFee x o ≤ scanAllowance j hd ^ 30 := by
  have hx : (j.single hd).measure ≤ scanAllowance j hd := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have h := hz.large
  have h₂ : 2 ≤ scanAllowance j hd := by omega
  have hP := Nat.pow_le_pow_left (hz.degree.trans (Nat.pow_le_pow_left hx 6)) 2
  rw [← pow_mul] at hP
  have hr := o.length.trans hP
  have ht := o.bound.trans (Size.mul hr (Size.plus h₂ hP (Size.one (by omega : 1 ≤ scanAllowance j hd))))
  exact Size.plus h₂ (Size.plus h₂ (GI.Vector.Affine.Frame.orbit_fee hz)
    (GI.Vector.Affine.Frame.origin_fee hz)) (Size.plus h₂ hr ht)

def simpleWork (a : ℕ) (r : Rates) (u : Monomial) :=
  (Perfect.raise ⟨1,13⟩ 30).plus (u.plus (perfectWork a r))

def simpleCalls (r : Rates) (v : Monomial) := v.plus (calls r)

theorem simple_priced {u v : Monomial} (hp : T.Priced)
    (hA : ∀ y, (A y).localCost f ≤ u.eval (Scales.mk d).F j.measure ∧
      ((A y).requests f).length ≤ v.eval (Scales.mk d).P j.measure) :
    (simple hg hz ht H T h hs A x).localCost f ≤ (simpleWork a r u).eval (Scales.mk d).F j.measure ∧
    ((simple hg hz ht H T h hs A x).requests f).length ≤
      (simpleCalls r v).eval (Scales.mk d).P j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  let o := x.screen (cap j hd) hs
  have hscan : scanFee x o ≤ (Perfect.raise ⟨1,13⟩ 30).eval (Scales.mk d).F j.measure := by
    rw [Perfect.raise_eval,Monomial.eval,pow_one]
    exact (scan_price hz x o).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (j.single_size hd)) _)
  have hw := Monomial.plus_eval u (perfectWork a r) (Scales.mk d).F_pos h₂
  have hc := Monomial.plus_eval v (calls r) (Scales.mk d).P_pos h₂
  simp only [simple,Query.localCost,Query.requests,decideCase]
  refine And.imp (fun hw' => (Nat.add_le_add hscan (le_trans hw' hw)).trans
    (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)) (fun hc' => le_trans hc' hc) ?_
  cases (x.screen (cap j hd) hs).out with
  | inl => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | inr t =>
    obtain ⟨z,hl⟩ := t
    cases z with
    | linear t he =>
      obtain ⟨h₁,h₂⟩ := hl.down.moving cap_pos t he
      obtain ⟨hw,hc⟩ := hA ⟨t,x.target+t,h₁,h₂⟩
      exact ⟨hw.trans (Nat.le_add_right _ _),hc.trans (Nat.le_add_right _ _)⟩
    | perfect w hn =>
      obtain ⟨hw,hc⟩ := perfect_priced hg hz ht H T h hs hn w f hp
      exact ⟨hw.trans (Nat.le_add_left _ _),hc.trans (Nat.le_add_left _ _)⟩

end GI.Faithful.Ordinary.Elementary.Available
