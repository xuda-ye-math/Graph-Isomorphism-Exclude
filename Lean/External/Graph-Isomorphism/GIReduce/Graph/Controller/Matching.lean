module

public import GIReduce.Graph.Controller.Leaders

@[expose] public section

/-!
# Partial matchings of components

An entry stores an actual isomorphism into its assigned target.
The matching is injective on its assigned components. A successful
trial can extend it by any unused target.
-/

noncomputable section

namespace GI.Graph.Greedy

open SimpleGraph

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

abbrev Target (H : SimpleGraph (Fin n)) (c : G.ConnectedComponent) :=
  Σ z : H.ConnectedComponent, c.toSimpleGraph ≃g z.toSimpleGraph

structure Matching (G H : SimpleGraph (Fin n)) where
  image : ∀ c : G.ConnectedComponent, Option (Target H c)
  unique : ∀ {c c' : G.ConnectedComponent} {u : Target H c} {v : Target H c'},
    image c = some u → image c' = some v → u.1 = v.1 → c = c'

namespace Matching

variable (p : Matching G H)

def empty (G H : SimpleGraph (Fin n)) : Matching G H where
  image _ := none
  unique := by intro c c' u v h; contradiction

def Free (c : G.ConnectedComponent) := p.image c = none

def Unused (z : H.ConnectedComponent) :=
  ∀ c (u : Target H c), p.image c = some u → u.1 ≠ z

/-- Combinatorial extension of the current component assignments. -/
def Extendible : Prop :=
  ∃ π : G.ConnectedComponent ≃ H.ConnectedComponent,
    (∀ c, Nonempty (c.toSimpleGraph ≃g (π c).toSimpleGraph)) ∧
    (∀ c (u : Target H c), p.image c = some u → π c = u.1)

def Viable := Nonempty (G ≃g H) → p.Extendible

theorem empty_viable : (empty G H).Viable := by
  intro iso
  obtain ⟨π,hπ⟩ := (iso_iff_components (G := G) (H := H)).mp iso
  exact ⟨π,hπ,fun _ _ h => by contradiction⟩

def Extends (q : Matching G H) : Prop :=
  ∀ c (u : Target H c), q.image c = some u → p.image c = some u

theorem extends_refl : p.Extends p := fun _ _ h => h

variable {p} {q z : Matching G H}

theorem Extends.trans (h : p.Extends q) (k : q.Extends z) : p.Extends z :=
  fun c u e => h c u (k c u e)

theorem Extends.free (h : p.Extends q) {c : G.ConnectedComponent} (hc : p.Free c) :
    q.Free c := by
  unfold Free at *
  cases e : q.image c with
  | none => rfl
  | some u => have := h c u e; rw [hc] at this; contradiction

theorem Extends.unused (h : p.Extends q) {t : H.ConnectedComponent} (ht : p.Unused t) :
    q.Unused t := fun c u e => ht c u (h c u e)

variable {c : G.ConnectedComponent} (u : Target H c)

open Classical in
def nextImage (p : Matching G H) (a : G.ConnectedComponent) : Option (Target H a) :=
  if e : c = a then some (e ▸ u) else p.image a

theorem next_same (p : Matching G H) : nextImage u p c = some u := by
  simp [nextImage]

theorem next_other (p : Matching G H) {a : G.ConnectedComponent} (hne : c ≠ a) :
    nextImage u p a = p.image a := by simp [nextImage,hne]

def insert (p : Matching G H) (unused : p.Unused u.1) : Matching G H where
  image := nextImage u p
  unique := by
    intro a b x y hx hy eq
    by_cases ca : c = a
    · subst a
      rw [next_same] at hx
      obtain rfl := Option.some.inj hx
      by_cases cb : c = b
      · exact cb
      · rw [next_other u p cb] at hy
        exact (unused _ _ hy eq.symm).elim
    · rw [next_other u p ca] at hx
      by_cases cb : c = b
      · subst b
        rw [next_same] at hy
        obtain rfl := Option.some.inj hy
        exact (unused _ _ hx eq).elim
      · rw [next_other u p cb] at hy
        exact p.unique hx hy eq

theorem insert_extends (free : p.Free c) (unused : p.Unused u.1) :
    (p.insert u unused).Extends p := by
  intro a x hx
  have ne : c ≠ a := by
    rintro rfl
    rw [show p.image c = none from free] at hx
    contradiction
  exact (next_other u p ne).trans hx

theorem insert_used (unused : p.Unused u.1) : ¬ (p.insert u unused).Free c := by
  change nextImage u p c ≠ none
  rw [next_same]
  simp

end Matching
end GI.Graph.Greedy
