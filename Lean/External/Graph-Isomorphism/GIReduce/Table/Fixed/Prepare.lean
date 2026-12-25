module

public import GITheory.Table.Fixed.Branch
public import GIReduce.Table.Fixed.Matrix

@[expose] public section

/-!
# Computing the conjugation table

Every cell imposes three conditions in H. The two transporter cosets
are computed by orbit search and compressed before a request. The old
entry is shifted by the inverse alignment. No new ambient group appears.
-/

namespace GI.Tables.Fixed.OrbitLayer

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    {B U : Subgroup H} [B.Normal] [U.Normal] [DecidablePred (· ∈ B)]
    {ρ : RightAction H (Fin n)} (p : OrbitLayer ρ U) (L : Transversal B U)
    (a : Fin p.count) (c : Cells H n) (u : H)

def constraints (i j : L.Index) : List (Answer H) :=
  let x := p.child a
  [shrink S.base (transporter S.base ρ x x),
    shrink S.base (transporter S.base L.action i j),
    shift u⁻¹ (c (p.row L a i) (ρ.act (p.row L a j) u))]

theorem constraints_exact (i j : L.Index) :
    Listed.all (p.constraints S L a c u i j) = p.branch L a (entries c) u i j := by
  ext g
  simp only [constraints, Listed.all, Set.mem_ofPred_eq, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, shrink_exact,
    transporter_exact, shift_iff, inv_inv, branch, entries]

theorem constraints_compact (hc : SmallCells s c) (i j : L.Index) :
    ∀ z ∈ p.constraints S L a c u i j, Compact s z := by
  simp only [constraints, List.forall_mem_cons]
  exact ⟨shrink_compact _ _, shrink_compact _ _, shift_compact _ (hc _ _),
    fun _ h => False.elim (List.not_mem_nil h)⟩

def prepareUnits (n f s : ℕ) := (n + f + 1) * (2 * s ^ 2 + 1)

def prepare : Cmd R r t (Cells H L.reps.length) :=
  .charge (L.reps.length ^ 2 * prepareUnits n L.reps.length s * t.measure R ^ r.operation)
    (matrix fun i j => S.impose r t hd (p.constraints S L a c u i j))

variable (f : Replies R r t)

theorem prepare_exact (h : Valid f (p.prepare S r t hd L a c u)) :
    entries ((p.prepare S r t hd L a c u).run f) = p.branch L a (entries c) u := by
  rw [prepare, Query.run]
  apply matrix_exact _ _ _ _ h
  intro i j hv
  rw [← p.constraints_exact S]
  exact S.impose_exact _ _ _ _ _ hv

theorem prepare_compact : SmallCells s ((p.prepare S r t hd L a c u).run f) := by
  rw [prepare, Query.run]
  exact matrix_compact _ _ (fun i j => S.impose_compact _ _ _ _ _)

def prepareLimits (n m : ℕ) : Query.Limits :=
  let N := t.measure R
  let fee := N ^ r.operation
  ⟨m ^ 2 * prepareUnits n m s * fee + m ^ 2 *
      (5 * (s ^ 2 + 1) * fee + 5 * N ^ (15 + r.operation)), m ^ 2 * 4, N ^ 13⟩

theorem prepare_within (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (p.prepare S r t hd L a c u)
      (prepareLimits (R := R) r t n L.reps.length) := by
  apply Charges.charge
  apply matrix_within (b := ⟨5 * (s ^ 2 + 1) * t.measure R ^ r.operation +
    5 * t.measure R ^ (15 + r.operation), 4, t.measure R ^ 13⟩)
  exact fun i j => S.impose_within _ _ _ _ _ (p.constraints_compact S L a c u hc i j)

end GI.Tables.Fixed.OrbitLayer
