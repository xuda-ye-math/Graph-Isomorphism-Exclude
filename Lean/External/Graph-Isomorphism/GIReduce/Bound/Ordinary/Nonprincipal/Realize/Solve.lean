module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Limits
public import GIReduce.Vector.Affine.SingleExponential.Policy

@[expose] public section

/-!
# A nonprincipal equation with a local permutation cover

The search either returns a complete answer or produces a perfect
section. In the latter case the compatible table uses the full
cover, with its permutation action entirely in the local allowance.
The charges record chief rounds and sections, cell preparation
and the local table algorithm. The caller chooses a single table construction for the run.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables GI.Vector.Affine.Job

def cap (a : ℕ) := (Monomial.mk 1 0).product (size a).asWork

def calls (r : Rates) (a : ℕ) := (Table.price r).calls.substitute (Matching.packet (extent a))

def tableWork (r : Rates) (a : ℕ) :=
  (Table.price r).work.substitute (Matching.packet (extent a)).asWork

def work (r : Rates) (a : ℕ) := (Perfect.raise (cap a) 26).plus
  ((Perfect.raise (cap a) (12 + Seed.pairPower a)).plus (tableWork r a))

variable {d p a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {F : Frame j}
    {hd : 5 ≤ d} {c : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (Seed.orbitScale d a * (j.single hd).measure))
    (hl : Fintype.card P ≤ F.maxLog * Seed.orbitScale d a)
    (H : Support c r a j)
    (T : Tables.Reduction r d)
    {x : GI.Vector.Affine.Job N} (hs : N.action.Simple)
    (hn : ¬ GI.Vector.Affine.Principal N.action x.f)

theorem cap_bound (a : ℕ) (j : Internal d) (hd : 5 ≤ d) :
    projectedCap d (Seed.orbitScale d a * (j.single hd).measure) ≤
      (cap a).eval (Scales.mk d).F j.measure := by
  rw [cap,Monomial.product_eval,Monomial.eval,pow_one,pow_zero,mul_one]
  exact Nat.mul_le_mul_left _ ((size_bound a j hd).trans ((size a).work_eval
    (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))

variable [method : Seed.Policy d]

def useTable (w : x.Seed) : Query (fun u : F.Request c => u.val.Reply) N.Raw :=
  .charge (directFee (Seed.orbitScale d a * (j.single hd).measure))
    (Table.Local.run T (limits hg hz hl H (w.selected_small hs hn hz)))

def solve : Query (fun u : F.Request c => u.val.Reply) N.Raw :=
  let z := x.first hs hn
  .charge (z.rounds + z.steps) <|
    match z.out with
    | .inl y => .done y.answer
    | .inr w => useTable hg hz hl H T hs hn w

variable (f : ∀ u : F.Request c, u.val.Reply)

theorem correct (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (solve hg hz hl H T hs hn).requests f, u.val.Good (f u)) :
    x.Good ((solve hg hz hl H T hs hn).run f) := by
  simp only [solve,Query.run,Query.requests] at hf ⊢
  generalize (x.first hs hn).out = z at hf ⊢
  cases z with
  | inl y => exact ⟨y.correct,y.short⟩
  | inr w =>
    exact w.selected_good hs hn (Table.Local.correct T
      (limits hg hz hl H (w.selected_small hs hn hz)) f ht hp hf)

omit [DecidableEq P] method in
include hz in
theorem search_bound (z : x.SearchResult (Fintype.card P ^ 2)) :
    z.rounds + z.steps ≤ (cap a).eval (Scales.mk d).F j.measure ^ 26 := by
  have hx := (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos).trans (cap_bound a j hd)
  have h₂ := (by decide : 2 ≤ 16).trans (hz.large.trans hx)
  have hp := Nat.pow_le_pow_left (hz.degree.trans (Nat.pow_le_pow_left hx 6)) 2
  rw [← pow_mul] at hp
  have hr := z.length.trans hp
  have ht := z.bound.trans (Size.mul hr (Size.plus h₂ hp (Size.one ((by decide : 1 ≤ 2).trans h₂))))
  exact Size.plus h₂ hr ht

theorem table_priced (w : x.Seed) (hp : T.Priced) :
    (useTable hg hz hl H T hs hn w).localCost f ≤
      ((Perfect.raise (cap a) (12 + Seed.pairPower a)).plus (tableWork r a)).eval
        (Scales.mk d).F j.measure ∧
    ((useTable hg hz hl H T hs hn w).requests f).length ≤
      (calls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc,_⟩ := Table.Local.priced T
    (limits hg hz hl H (w.selected_small hs hn hz)) f hd hp
  have hm := measure hg hz (w.selected_small hs hn hz)
  simp only [useTable,Query.localCost,Query.requests]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure))
    rw [Perfect.raise_eval,tableWork,Monomial.substitute_eval]
    exact Nat.add_le_add ((direct_price (d := d) a hz.large).trans
      (Nat.pow_le_pow_left (cap_bound a j hd) _)) (hw.trans (Monomial.mono_size _ _
        (hm.trans ((Matching.packet (extent a)).work_eval (sc := Scales.mk d)
          ((by decide : 2 ≤ 5).trans hd) _))))
  rw [calls,Monomial.substitute_eval]
  exact hc.trans (Monomial.mono_size _ _ hm)

theorem priced (hp : T.Priced) :
    (solve hg hz hl H T hs hn).localCost f ≤ (work r a).eval (Scales.mk d).F j.measure ∧
    ((solve hg hz hl H T hs hn).requests f).length ≤
      (calls r a).eval (Scales.mk d).P j.measure := by
  have hscan : (x.first hs hn).rounds + (x.first hs hn).steps ≤
      (Perfect.raise (cap a) 26).eval (Scales.mk d).F j.measure := by
    rw [Perfect.raise_eval]
    exact search_bound hz (x.first hs hn)
  simp only [solve,Query.localCost,Query.requests,work]
  refine And.imp (fun hw => (Nat.add_le_add hscan hw).trans
    (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure)))
    (fun hc => hc) ?_
  cases (x.first hs hn).out with
  | inl => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | inr w => exact table_priced hg hz hl H T hs hn f w hp

end GI.Faithful.Ordinary.OrbitSolver
