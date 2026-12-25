module

public import GIReduce.Table.Fixed.Prefix.Assemble

@[expose] public section

/-!
# Applying the radical traversal to the residual block

The ambient presentation used inside the traversal has extra identity
generators. Every outgoing question is transferred back to the original
presentation. Both the domain guard and the length estimate survive.
-/

namespace GI.Tables.Fixed.Prefix

open GI.Faithful GI.Tables.Fixed.Cost

variable {G : Type} [Group G] {d s k a : ℕ} {R : Numbered d s G} {t : Tables.Input G}
    {r : Rates} (hd : 5 ≤ d) (aut : Simple.ExceptionalAut d a) (M : Merge r d)
    (x : Residual R t k) (P : Prepared (task x).image a)

def traverseRows : Cmd (Power.presentation R t 13) (rates r a) t (Answer x.acting) :=
  assemble (y := (task x).image) (task x).projection (Power.scope x.scope t 13)
    hd aut M t P x.action (task x).low_eq.le x.restricted

abbrev resultRates (r : Rates) (a : ℕ) := Power.rates (rates r a) 13

def solve : Cmd R (resultRates r a) t (Answer x.acting) :=
  .charge (t.measure (Power.presentation R t 13) ^ 2 * t.measure R ^ r.operation)
    (Power.resize R (rates r a) t 13 (Power.size R t 13) (traverseRows hd aut M x P))

variable (f : Replies R (resultRates r a) t)

theorem solve_exact (hm : M.Correct) (hc : Compatible x.source (entries x.c))
    (hv : Valid f (solve hd aut M x P)) :
    Exact ((solve hd aut M x P).run f) (Matches x.action (entries x.restricted)) := by
  rw [Valid,solve,Query.requests] at hv
  rw [solve,Query.run,Power.resize_run,traverseRows]
  exact assemble_sound (y := (task x).image) (task x).projection (Power.scope x.scope t 13)
    hd aut M P (Power.induced R (rates r a) t 13 (Power.size R t 13) f) hm
    x.action (task x).low_eq.le x.restricted (x.compatible hc)
    (Power.resize_valid _ _ _ _ _ _ _ hv)

theorem solve_short : Compact s ((solve hd aut M x P).run f) := by
  rw [solve,Query.run,Power.resize_run,traverseRows]
  exact assemble_short (y := (task x).image) (task x).projection (Power.scope x.scope t 13)
    hd aut M P (Power.induced R (rates r a) t 13 (Power.size R t 13) f)
    x.action (task x).low_eq.le x.restricted

abbrev limit (R : Numbered d s G) (t : Tables.Input G) (r : Rates) (a : ℕ) :=
  Power.W R (rates r a) t 13

theorem solve_price (F : First (task x).image) (hf : IsMulCommutative F.U)
    (hm : M.Priced) (hc : SmallCells s x.c) :
    Query.Within (fun q => q.val.measure R) f (solve hd aut M x P)
      ⟨limit R t r a ^ 62,limit R t r a ^ 61,limit R t r a ^ 13⟩ := by
  have hN := Power.original R t 13
  have hg := (Represented.gens_length x).trans (Nat.pow_le_pow_left hN 3)
  have hh := Power.fourth R t 13 (Nat.pow_le_pow_left (task x).rows 14)
  have hb := (task x).rows.trans hN
  have he := assemble_price (y := (task x).image) (task x).projection (Power.scope x.scope t 13)
    hd aut M P (Power.induced R (rates r a) t 13 (Power.size R t 13) f) F hf hm hN hg hh
    x.action (task x).low_eq.le x.restricted (x.p.positive _)
    (hb.trans (Nat.le_self_pow (by decide) _)) (x.restricted_small hc)
  have hu := Power.resize_within R (rates r a) t 13 (Power.size R t 13) _ f
    (Power.question_mono R _) he
  have hl := Power.large R (rates r a) t 13
  have hw := Size.plus (Power.two R (rates r a) t 13) (Power.setup_bound R (rates r a) t 13)
    (Nat.pow_le_pow_left hl 61)
  exact Charges.raise (Charges.charge _ hu) hw (Nat.pow_le_pow_left hl 61)
    (Nat.pow_le_pow_left hl 13)

end GI.Tables.Fixed.Prefix
