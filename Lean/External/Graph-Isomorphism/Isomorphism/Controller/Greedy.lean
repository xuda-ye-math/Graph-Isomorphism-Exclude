module

public import Isomorphism.Controller.Rooted
public import GIReduce.Graph.Controller.Eligibility

@[expose] public section

/-!
# Greedy component comparisons on the original vertices

A negative test excludes only a particular rooted pair. A successful
test makes its whole source component unavailable. Either kind of
exclusion persists when the matching is extended.
-/

noncomputable section

namespace GI.Graph.Greedy

open GI.Graph.Search

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {r t : Rows n}
  {a b : Fin n} {p q : Matching G H}

def assigned (u : Rooted.Map G H a b) : Target H (Rooted.At G a) :=
  ⟨Rooted.At H b,u.val⟩

theorem sparse_bound (u : Rooted.Map G H a b) (i : Fin n) : Rooted.sparse u i ≤ n := by
  unfold Rooted.sparse
  split
  · exact Fin.isLt _
  · exact Nat.zero_le _

theorem assigned_fields (u : Rooted.Map G H a b) (unused : p.Unused (Rooted.At H b)) :
    (p.insert (assigned u) unused).fieldsOf = overlay p.fieldsOf (Rooted.sparse u) := by
  funext i
  by_cases h : G.connectedComponentMk i = Rooted.At G a
  · let x : Rooted.At G a := ⟨i,h⟩
    have e := (p.insert (assigned u) unused).fields_set
      (u := assigned u) (Matching.next_same _ _) x
    change (p.insert (assigned u) unused).fieldsOf x.val = _
    rw [e]
    simp [overlay,Rooted.sparse,h,assigned,x]
    rfl
  · have eq : (p.insert (assigned u) unused).image (G.connectedComponentMk i) =
        p.image (G.connectedComponentMk i) := Matching.next_other _ _ (Ne.symm h)
    unfold overlay Rooted.sparse
    rw [dite_eq_right h,ite_eq_left rfl]
    simp only [Matching.fieldsOf, Matching.fieldAt,eq]

theorem map_sizes (hr : Presents r G) (ht : Presents t H) (u : Rooted.Map G H a b) :
    componentSize r a = componentSize t b ∧ score r a = score t b := by
  let c := Rooted.At G a
  let z := Rooted.At H b
  let x : c := ⟨a,rfl⟩
  let y : z := ⟨b,rfl⟩
  have eq : u.val x = y := Subtype.ext u.property
  change componentSize r x.val = componentSize t y.val ∧ score r x.val = score t y.val
  rw [size_component hr c x,size_component ht z y,score_component hr c x,score_component ht z y]
  exact ⟨Nat.card_congr u.val.toEquiv, by rw [← eq,peak_iso]⟩

def Excluded (r : Rows n) (p : Matching G H) (a b : Fin n) : Prop :=
  leader r a = true → p.Free (Rooted.At G a) → p.Unused (Rooted.At H b) →
    ¬ Nonempty (Rooted.Map G H a b)

def Settled (r : Rows n) (p : Matching G H) (a : Fin n) : Prop :=
  leader r a = true → Nonempty (G ≃g H) → ¬ p.Free (Rooted.At G a)

theorem Excluded.mono (h : Excluded r p a b) (ext : q.Extends p) : Excluded r q a b :=
  fun lead free unused => h lead (ext.free free) (ext.unused unused)

theorem Settled.mono (h : Settled r p a) (ext : q.Extends p) : Settled r q a :=
  fun lead iso free => h lead iso (ext.free free)

theorem excluded_skip (hr : Presents r G) (ht : Presents t H)
    (skip : eligible r t p.fieldsOf a b = false) : Excluded r p a b := by
  rintro lead free unused ⟨u⟩
  have bounds := map_sizes hr ht u
  have can := (eligible_iff (r := r) (t := t) p a b).mpr
    ⟨lead,bounds.1,bounds.2,free,unused⟩
  rw [can] at skip
  contradiction

theorem excluded_insert (u : Rooted.Map G H a b) (unused : p.Unused (Rooted.At H b)) :
    Excluded r (p.insert (assigned u) unused) a b :=
  fun _ free => False.elim (Matching.insert_used (assigned u) unused free)

private theorem has_root (a : Fin n) {z : H.ConnectedComponent}
    (u : (Rooted.At G a).toSimpleGraph ≃g z.toSimpleGraph) (unused : p.Unused z) :
    ∃ b : Fin n, p.Unused (Rooted.At H b) ∧ Nonempty (Rooted.Map G H a b) := by
  have f (b : Fin n) (eq : (u ⟨a,rfl⟩).val = b) (hz : Rooted.At H b = z) :
      p.Unused (Rooted.At H b) ∧ Nonempty (Rooted.Map G H a b) := by
    subst z
    exact ⟨unused,⟨u,eq⟩⟩
  exact ⟨_,f _ rfl (u ⟨a,rfl⟩).property⟩

theorem settled_row (h : p.Viable) (all : ∀ b, Excluded r p a b) :
    Settled r p a := by
  intro lead iso free
  obtain ⟨_,unused,⟨u⟩⟩ := Matching.available (h iso) free
  obtain ⟨b,hb,w⟩ := has_root a u unused
  exact all b lead free hb w

theorem settled_all (hr : Presents r G) (all : ∀ a, Settled r p a) (iso : Nonempty (G ≃g H)) :
    p.Complete := by
  apply p.complete_iff.mpr
  intro c
  obtain ⟨a,ha⟩ := leader_exists hr c
  have e : Rooted.At G a.val = c := a.property
  rw [← e]
  exact all _ ha iso

end GI.Graph.Greedy
