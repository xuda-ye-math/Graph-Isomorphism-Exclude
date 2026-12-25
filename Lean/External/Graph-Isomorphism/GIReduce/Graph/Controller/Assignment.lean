module

public import GIReduce.Graph.Controller.Exchange

@[expose] public section

/-!
# Encoding a partial assignment

There is one field per original source vertex. Zero marks an unassigned
component. A used target component is detected by looking for a single
one-based target label because each stored component map is onto.
-/

noncomputable section

namespace GI.Graph.Greedy.Matching

open SimpleGraph

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

def fieldAt (p : Matching G H) (c : G.ConnectedComponent) (x : c) : ℕ :=
  match p.image c with
  | none => 0
  | some u => (u.2 x).val.val+1

def fieldsOf (p : Matching G H) (i : Fin n) : ℕ :=
  p.fieldAt (G.connectedComponentMk i) ⟨i,rfl⟩

variable (p : Matching G H)

theorem fields_at (c : G.ConnectedComponent) (x : c) :
    p.fieldsOf x.val = p.fieldAt c x := by
  rcases x with ⟨x,hx⟩
  change G.connectedComponentMk x = c at hx
  subst c
  rfl

theorem fields_set {c : G.ConnectedComponent} {u : Target H c}
    (h : p.image c = some u) (x : c) : p.fieldsOf x.val = (u.2 x).val.val + 1 := by
  rw [fields_at p c x,fieldAt,h]

theorem fields_bound (x : Fin n) : p.fieldsOf x ≤ n := by
  unfold fieldsOf fieldAt
  split
  · exact Nat.zero_le _
  · exact Fin.isLt _

theorem free_iff (a : Fin n) : p.Free (G.connectedComponentMk a) ↔ p.fieldsOf a = 0 := by
  unfold Free fieldsOf fieldAt
  cases p.image (G.connectedComponentMk a) <;> simp

theorem unused_iff (b : Fin n) :
    p.Unused (H.connectedComponentMk b) ↔ ∀ i, p.fieldsOf i ≠ b.val+1 := by
  constructor
  · intro unused i he
    let c := G.connectedComponentMk i
    let x : c := ⟨i,rfl⟩
    cases h : p.image c with
    | none => exact (Nat.succ_ne_zero _ (he.symm.trans ((p.free_iff i).mp h)))
    | some u =>
      have h₁ : (u.2 x).val = b := Fin.ext (Nat.succ.inj ((p.fields_set h x).symm.trans he))
      exact unused c u h ((u.2 x).property.symm.trans (congrArg H.connectedComponentMk h₁))
  · intro no c u hu he
    let y : u.1 := ⟨b,he.symm⟩
    obtain ⟨x,hx⟩ := u.2.surjective y
    apply no x.val
    rw [p.fields_set hu x,hx]

def Complete := ∀ i, p.fieldsOf i ≠ 0

theorem complete_iff : p.Complete ↔ ∀ c, ¬ p.Free c := by
  constructor
  · intro h c hc
    obtain ⟨x⟩ := c.connected_toSimpleGraph.nonempty
    have ex : G.connectedComponentMk x.val = c := x.property
    exact h x.val ((p.free_iff _).mp (by rwa [ex]))
  · intro h i hi
    exact h _ ((p.free_iff _).mpr hi)

@[simp] theorem empty_fields : (empty G H).fieldsOf = fun _ => 0 := rfl

end GI.Graph.Greedy.Matching
