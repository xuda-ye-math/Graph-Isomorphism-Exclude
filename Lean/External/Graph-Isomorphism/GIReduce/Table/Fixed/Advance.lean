module

public import GIReduce.Table.Fixed.Abelian

@[expose] public section

/-!
# Aligning every pair of parents

An unreachable pair is immediately empty. On success pass the orbit
transporter to the chosen local operation. The exactness and compactness
arguments are the same at abelian and nonabelian layers.
-/

namespace GI.Tables.Fixed.OrbitLayer

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} (S : Scope R H) {r : Rates} {t : Tables.Input G}
    {U : Subgroup H} {ρ : RightAction H (Fin n)} (p : OrbitLayer ρ U)
    (visit : Fin p.count → H → Cmd R r t (Answer H))

def align (a b : Fin p.count) : Cmd R r t (Answer H) :=
  .charge ((p.count + 1) * (2 * s ^ 2 + 1) * t.measure R ^ r.operation)
    (match transporter S.base p.action a b with
      | none => .done none
      | some z => visit a z.rep)

def advance : Cmd R r t (Cells H p.count) := matrix (p.align S visit)

variable (f : Replies R r t) (T : Table H (Fin n))

theorem align_exact
    (hv : ∀ a u, Valid f (visit a u) →
      Exact ((visit a u).run f) (p.layer.table T a (p.action.act a u)))
    (a b : Fin p.count) (h : Valid f (p.align S visit a b)) :
    Exact ((p.align S visit a b).run f) (p.layer.table T a b) := by
  have ht := transporter_exact S.base p.action a b
  rw [Valid, align, Query.requests] at h
  rw [align, Query.run]
  cases he : transporter S.base p.action a b with
  | none =>
    rw [he] at ht
    ext g
    exact iff_of_false id (fun hg => show g ∈
      (GeneratorCoset.interpret (none : Answer H)).solutions from ht.symm ▸
        (show g ∈ {x | p.action.act a x = b} from ((p.layer.table_iff _ _ _ _).mp hg).1))
  | some z =>
    rw [he] at ht h
    have hz : p.action.act a z.rep = b := Set.ext_iff.mp ht z.rep |>.mp (mem_rightSet_self _ _)
    exact hz ▸ hv a z.rep h

theorem advance_exact
    (hv : ∀ a u, Valid f (visit a u) →
      Exact ((visit a u).run f) (p.layer.table T a (p.action.act a u)))
    (h : Valid f (p.advance S visit)) :
    entries ((p.advance S visit).run f) = p.layer.table T :=
  matrix_exact _ _ _ (p.align_exact S visit f T hv) h

theorem advance_compact (hv : ∀ a u, Compact s ((visit a u).run f)) :
    SmallCells s ((p.advance S visit).run f) := by
  apply matrix_compact
  intro a b
  rw [align, Query.run]
  split
  · exact fun _ h => by contradiction
  · exact hv _ _

theorem advance_within {q : Query.Limits}
    (hv : ∀ a u, Query.Within (fun z => z.val.measure R) f (visit a u) q) :
    Query.Within (fun z => z.val.measure R) f (p.advance S visit)
      ⟨p.count ^ 2 * ((p.count + 1) * (2 * s ^ 2 + 1) * t.measure R ^ r.operation + q.work),
        p.count ^ 2 * q.calls, q.bits⟩ := by
  apply matrix_within (b := ⟨(p.count + 1) * (2 * s ^ 2 + 1) *
    t.measure R ^ r.operation + q.work, q.calls, q.bits⟩)
  intro i j
  apply Charges.charge
  split
  · exact Charges.done _
  · exact hv _ _

end GI.Tables.Fixed.OrbitLayer
