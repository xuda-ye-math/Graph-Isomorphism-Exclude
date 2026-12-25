module

public import GIReduce.Bound.Ordinary.Linked.Local

@[expose] public section

/-!
# Translating a solved source stabilizer back to its entry

The stored representative need only move the row index correctly.
The local solver absorbs the entire point action of this transporter.
Empty row transporters are recognized before sending any query.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    (i j : Fin k)

def transporter := Tables.transporter t.coverNumbered t.S.labels i j

theorem moves {u : GeneratorCoset G} (h : t.transporter i j = some u) :
    t.S.labels.act i u.rep = j := by
  have he := Tables.transporter_exact t.coverNumbered t.S.labels i j
  rw [← transporter,h] at he
  exact he.le (mem_rightSet_self _ _)

theorem missing (h : t.transporter i j = none) : t.cell i j = ∅ := by
  have he := Tables.transporter_exact t.coverNumbered t.S.labels i j
  rw [← transporter,h] at he
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  exact he.ge (show t.S.labels.act i g = j from hg.1)

def translate (z : G) (v : Answer (t.S.isotropy i)) : Answer G :=
  Matching.Problem.translate z (v.map (GeneratorCoset.project (t.S.isotropy i).subtype))

theorem translate_exact (z : G) (hz : t.S.labels.act i z = j) (v : Answer (t.S.isotropy i))
    (hv : ∀ g, g ∈ values v ↔ t.S.rowMatch t.source t.target i z g) :
    values (t.translate i z v) = t.cell i j := by
  change _ = t.S.entry t.source t.target i j
  rw [t.S.entry_image _ _ i hz]
  ext g
  rw [values,translate,Matching.Problem.mem_translate,projected_solutions]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u,(hv u).mp hu,by change (t.S.isotropy i).subtype u * z = g; rw [he,inv_mul_cancel_right]⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨u,(hv u).mpr hu,(mul_inv_cancel_right u.val z).symm⟩

theorem translate_short (z : G) {v : Answer (t.S.isotropy i)} (h : Tables.Compact m v) :
    Tables.Compact m (t.translate i z v) := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hu
  simp only [GeneratorCoset.project,List.length_map]
  exact h _ hx

end GI.Faithful.Linked.Input
