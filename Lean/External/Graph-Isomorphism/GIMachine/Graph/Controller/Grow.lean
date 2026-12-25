module

public import GIMachine.Graph.Controller.Mask
public import GIMachine.Graph.Adjacency
public import GIReduce.Graph.Controller.Explore

@[expose] public section

/-!
# A finite gate for one breadth-first update

The test for the next mark of vertex y inspects the old marks
without changing them. Every possible predecessor x is tested in
the supplied order, with early termination on success.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len : ℕ} {s : State} {r : Rows n}

/-- A read-only row table with the scratch space for an update. -/
structure RowsAt (s : State) (table : ℕ) (r : Rows n) (len : ℕ) : Prop extends Space s where
  address : table = 14 ∨ table = 15
  order : s.reg 7 = ones n
  stored : ∃ tail, s.reg table = (Codec.rows n).put r ++ tail
  limit : (s.reg table).length ≤ len
  bounded : ∀ x, (r x).length ≤ n
  inner : s.reg 2 = []

theorem RowsAt.set (h : RowsAt s table r len) {i : ℕ} (hi : i = 3 ∨ i = 9 ∨ 17 ≤ i)
    (word : Bits) : RowsAt (s.set i word) table r len := by
  have address := h.address
  have e : (s.set i word).reg table = s.reg table := State.set_other _ (by omega) _
  exact ⟨⟨h.toScratch.set (by unfold external; omega) _,
    (State.set_other _ (by omega) _).trans h.source,
    (State.set_other _ (by omega) _).trans h.length,
    (State.set_other _ (by omega) _).trans h.index,
    (State.set_other _ (by omega) _).trans h.value⟩, address,
    (State.set_other _ (by omega) _).trans h.order, e.symm ▸ h.stored,
    e.symm ▸ h.limit, h.bounded, (State.set_other _ (by omega) _).trans h.inner⟩

def skipPredecessor (table : ℕ) : Gate :=
  negate (both (marked 17 2) (adjacent table 2 3))

def testMark (table : ℕ) : Gate :=
  either (marked 17 3) (negate (all 7 2 6 (skipPredecessor table)))

def predecessorFee (n len : ℕ) := 32*n+16 + adjacencyCost n len
def testFee (n len : ℕ) := 32*n+16 + allCost n (predecessorFee n len)

theorem predecessor_spec (h : RowsAt s table r len) (m : Mask n)
    (hm : s.reg 17 = List.ofFn m) (y : Fin n) (hy : s.reg 3 = ones (y.val+1)) (x : Fin n) :
    Holds (skipPredecessor table) (s.set 2 (ones (x.val+1))) (decide (unused r m y x))
      (predecessorFee n len) := by
  let u := s.set 2 (ones (x.val+1))
  have hs : Space u := h.toSpace.set (Or.inl rfl) _
  have mark := marked_spec hs.toScratch (table := 17) (key := 2)
    (by unfold external; decide) (by unfold external; decide) x m (by simp [u,hm]) rfl
  obtain ⟨tail, eq⟩ := h.stored
  have addr := h.address
  have here : u.reg table = s.reg table := State.set_other _ (by omega) _
  have adj := adjacent_spec hs addr (key := 2) (target := 3) (Or.inl rfl) (Or.inl rfl)
    (x := x) (y := y) (r := r) (len := len) rfl (by simp [u, hy]) tail
    (here.trans eq) (by rw [here]; exact h.limit) (h.bounded x)
  have e : decide (unused r m y x) = !(m x && decide (y ∈ r x)) := by
    unfold unused
    simp
  rw [e]
  exact (mark.both adj).negate

theorem testMark_spec (h : RowsAt s table r len) (m : Mask n)
    (hm : s.reg 17 = List.ofFn m) (y : Fin n) (hy : s.reg 3 = ones (y.val+1)) :
    Holds (testMark table) s (grow r m y) (testFee n len) := by
  have scan := holds_all (unused r m y) h.order h.inner h.spare
    (by decide) (by decide) (by decide) (predecessor_spec h m hm y hy)
  exact (marked_spec h.toScratch (by unfold external; decide) (by unfold external; decide) y m hm hy).either scan.negate

end GI.RAM.GraphControl
