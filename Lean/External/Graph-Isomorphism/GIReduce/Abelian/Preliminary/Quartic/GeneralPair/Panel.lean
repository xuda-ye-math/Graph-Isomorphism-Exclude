module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Lift

@[expose] public section

/-!
# Retaining every correlation in a single row

Grouping all active marks together makes every panel complete. No
kernel isolation, covering property or source transitivity is needed.
The comparison of full permutations is unchanged.
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful GI.Faithful.Linked

variable {G H Q : Type} [Group G] [Group H] [Group Q] {k n : ℕ} {D : Window Q k n}
    (P : Panel D G) (B : Panel D H)

def window (Q : Type) [Group Q] (n : ℕ) : Window Q 1 n where
  rows := 1
  owner := fun _ => 0
  active := fun _ => true

def merge : Panel (window Q n) G where
  top := P.top
  onto := P.onto
  action := P.action
  moves := fun _ _ _ => ⟨rfl,rfl⟩
  unused := fun _ _ h => (h rfl).elim

theorem complete : (merge P).Complete := by
  intro i g hg
  refine ⟨g,hg,?_,?_⟩
  · rw [mul_inv_cancel]
    exact (merge P).silent_one _
  intro j hj
  have h : j = i := Subsingleton.elim _ _
  subst j
  exact (hj (fun _ _ => Iff.rfl)).elim

theorem equalizer (v : Perm n) (active : ∀ i, D.active i) :
    ((merge P).twin (merge B)).equalizer 1 v⁻¹ = (P.twin B).equalizer 1 v⁻¹ := by
  have h := (merge P).equalizer (merge B) 1 v (fun _ h => (h rfl).elim)
    (fun _ h => (h rfl).elim)
  have h' := P.equalizer B 1 v (fun i h => (h (active i)).elim)
    (fun i h => (h (active i)).elim)
  rw [inv_one] at h h'
  exact h.trans h'.symm

end GI.Abelian.Preliminary.GeneralPair
