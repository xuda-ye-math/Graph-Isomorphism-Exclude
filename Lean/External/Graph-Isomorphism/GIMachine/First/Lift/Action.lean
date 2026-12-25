module
public import Mathlib.Logic.Equiv.Fin.Basic

public import GIMachine.First.Lift.Interface
public import GIMachine.Window.Compact.Membership

@[expose] public section

/-!
# The first-coordinate window in the disjoint-union action

Represent a pair by its action on a block of size p followed by a
block of size x. The window consists of the first p points in their
natural order. The argument is valid when either block is empty.
-/

namespace GI.RAM.First.Lift

open Window GraphIso

def block (p x : ℕ) : Table p × Table x →* Table (p+x) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp (Equiv.Perm.sumCongrHom _ _)

def front (p x : ℕ) : WinData :=
  (List.range p, Array.ofFn (fun i : Fin (p+x) => decide (i.val < p)))

theorem valid_front (p x : ℕ) : (front p x).Valid (p+x) := by
  refine ⟨Array.size_ofFn, List.nodup_range, ?_, ?_⟩
  · intro i h
    exact (List.mem_range.mp h).trans_le (Nat.le_add_right _ _)
  · intro i hi
    simp [front,getB,Array.getD_eq_getD_getElem?,hi]

variable {p x : ℕ}

theorem left (g : Table p × Table x) (i : Fin p) :
    block p x g (Fin.castAdd x i) = Fin.castAdd x (g.1 i) := by
  change finSumFinEquiv ((g.1.sumCongr g.2) (finSumFinEquiv.symm (Fin.castAdd x i))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem right (g : Table p × Table x) (i : Fin x) :
    block p x g (Fin.natAdd p i) = Fin.natAdd p (g.2 i) := by
  change finSumFinEquiv ((g.1.sumCongr g.2) (finSumFinEquiv.symm (Fin.natAdd p i))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem left_image (g : Table p × Table x) (i : Fin p) :
    get (PermData.ofPerm (block p x g)).1 i.val = (g.1 i).val := by
  have h := get_ofFn (fun j => (block p x g j).val) (Fin.castAdd x i)
  rw [left] at h
  exact h

theorem right_image (g : Table p × Table x) (i : Fin x) :
    get (PermData.ofPerm (block p x g)).1 (p+i.val) = p+(g.2 i).val := by
  have h := get_ofFn (fun j => (block p x g j).val) (Fin.natAdd p i)
  rw [right] at h
  exact h

theorem front_at (x : ℕ) (i : Fin p) : (front p x).1.getD i.val 0 = i.val := by
  simp [front,List.getD_eq_getElem?_getD]

theorem maps_iff (g : Table p × Table x) (u : Table p) :
    MapsWindowBy (front p x) (PermData.ofPerm (block p x g)) (PermData.ofPerm u) ↔
      g.1 = u := by
  have eq (i : Fin p) :
      get (PermData.ofPerm (block p x g)).1 ((front p x).1.getD i.val 0) =
        (front p x).1.getD (get (PermData.ofPerm u).1 i.val) 0 ↔ g.1 i = u i := by
    rw [front_at x i,left_image g i,show get (PermData.ofPerm u).1 i.val = (u i).val from
      get_ofFn (fun j => (u j).val) i, front_at x (u i),Fin.ext_iff]
  constructor
  · intro h
    apply Equiv.ext
    intro i
    exact (eq i).mp (h _ (by simp [front]))
  · intro h j hj
    simp [front] at hj
    exact (eq ⟨j,hj⟩).mpr (by rw [h])

/-- The first-block condition determines the entire permutation in the paired group. -/
theorem lift_exact (ps : List (Table p × Table x))
    (hi : Set.InjOn Prod.fst (listGroup ps : Set (Table p × Table x)))
    (y : Table p × Table x) (hy : y ∈ listGroup ps) :
    Sims.liftModel (p+x) (Compact.rows (ps.map (block p x))) (front p x)
      (PermData.ofPerm y.1) = PermData.ofPerm (block p x y) := by
  have group := Compact.rows_group (ps.map (block p x))
  rw [listGroup_map] at group
  have hit : (PermData.ofPerm (block p x y)).denote (p+x) ∈
      GensData.denote (p+x) (Compact.rows (ps.map (block p x))) := by
    rw [group,PermData.denote_ofPerm]
    exact ⟨y,hy,rfl⟩
  obtain ⟨hv,hm,he⟩ := Sims.liftModel_spec (Compact.rows_valid _) (valid_front p x)
    (PermData.valid_ofPerm _) hit ((maps_iff y y.1).mpr rfl)
  rw [group] at hm
  obtain ⟨z,hz,ez⟩ := hm
  have hd := PermData.eq_ofPerm_denote hv
  rw [← ez] at hd
  rw [hd] at he ⊢
  rw [hi hz hy ((maps_iff z y.1).mp he)]

end GI.RAM.First.Lift
