module

public import GIReduce.Vector.Affine.Assembly.Scale

@[expose] public section

/-!
# The simple nonprincipal affine solver

The perfect branch performs recognition once, fills the entire local
matrix, and uses at most one binary string instance. All answers include
the invisible kernel in the original cover. The counters track the
visible steps and external calls. They do not measure bit operations
for local group, matrix and data-management routines.
-/

noncomputable section

namespace GI.Vector.Affine.Job

open GI.Faithful GI.Tables.Fixed.Recognition

universe v
variable {p d k s a c : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,v} p P d}

structure Counters where
  rounds : ℕ
  sections : ℕ
  listed : ℕ
  entries : ℕ
  positions : ℕ
  diagonal : ℕ

def Counters.total (z : Counters) :=
  z.rounds + z.sections + z.listed + z.entries + z.positions + z.diagonal

variable (x : Job N) (E : Short.Engine) (h : Simple.ExceptionalAut.{0} d a)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def compute (r : x.SearchResult (Fintype.card P ^ 2)) : x.Reply × Counters :=
  match r.out with
  | .inl b => (b,⟨r.rounds,r.steps,0,0,0,0⟩)
  | .inr w =>
    let L := w.service (w.label 1) h hs hn
    let b := N.solve L.chart.action E L.allowed
    let he := (N.solve_exact L.chart.action E L.allowed).trans (L.exact hs)
    (x.finish b.1 he,⟨r.rounds,r.steps,L.listed,w.points.length ^ 2,L.requestsTotal,b.2⟩)

def nonprincipal : x.Reply × Counters := x.compute E h hs hn (x.first hs hn)

theorem compute_bound (r : x.SearchResult (Fintype.card P ^ 2))
    (hc : E.algorithm.Priced c) (hz : 16 ≤ s) (hd : p ≤ d)
    (hm : Nat.card N.V ≤ 2^((d+2+Nat.clog 2 s)^k)) :
    let z := (x.compute E h hs hn r).2
    z.rounds ≤ Fintype.card P ^ 2 ∧
    z.sections ≤ z.rounds * (Fintype.card P ^ 2 + 1) ∧
    z.listed ≤ listingBound d (Fintype.card P) ∧
    z.entries ≤ N.dimension ^ 2 ∧
    z.positions ≤ z.entries * (2 * Seed.Natural.letterCap d) ∧
    z.diagonal ≤ projectedCap d s ^ Short.diagonalExponent a k c := by
  unfold compute
  cases r.out with
  | inl b => exact ⟨r.length,r.bound,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | inr w =>
    let L := w.service (w.label 1) h hs hn
    exact ⟨r.length,r.bound,L.listing,Nat.pow_le_pow_left (w.row_bound hs hn) 2,L.requests_bound,
      Short.diagonal L.chart.action E hc L.allowed hz hd (L.small_domain hs hn hm)⟩

theorem nonprincipal_exact : GI.FiniteAlgebra.Transport.answers (x.nonprincipal E h hs hn).1.answer =
    {g | x.f g = x.target} := (x.nonprincipal E h hs hn).1.correct

end GI.Vector.Affine.Job
