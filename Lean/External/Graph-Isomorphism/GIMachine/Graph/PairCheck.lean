module

public import GIMachine.Graph.Adjacency
public import GIMachine.Graph.CheckWitness

@[expose] public section

/-!
# Testing injectivity and adjacency at an ordered pair

In this program an arbitrary candidate function is encoded as a vector,
so a repeated image is detected rather than excluded by the input type.
The two adjacency tests use the actual input row order.
-/

namespace GI.RAM.Witness

open Gate

variable {n : Nat} {r t : Rows n} {f : Fin n → Fin n} {s : State}

def candidate (f : Fin n → Fin n) := ((Codec.label n).vector n).put f

def wire (r t : Rows n) (f : Fin n → Fin n) := encodeInput r t ++ candidate f

def right (t : Rows n) (f : Fin n → Fin n) := (Codec.rows n).put t ++ candidate f

def left (r t : Rows n) (f : Fin n → Fin n) := (Codec.rows n).put r ++ right t f

theorem wire_eq (r t : Rows n) (f : Fin n → Fin n) :
    wire r t f = Codec.nat.put n ++ left r t f := by
  simp [wire, encodeInput, Codec.rowPair, Codec.pair, left, right]

structure Data (s : State) (r t : Rows n) (f : Fin n → Fin n) : Prop extends Space s where
  table : s.reg 0 = candidate f
  firstGraph : s.reg 14 = left r t f
  secondGraph : s.reg 15 = right t f
  order : s.reg 7 = ones n
  rBound : ∀ i, (r i).length ≤ n
  tBound : ∀ i, (t i).length ≤ n

theorem Data.set (h : Data s r t f) {i : Nat} (hi : i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 10) (w : Bits) :
    Data (s.set i w) r t f :=
  ⟨h.toSpace.set hi _, (State.set_other _ (by omega) _).trans h.table,
    (State.set_other _ (by omega) _).trans h.firstGraph,
    (State.set_other _ (by omega) _).trans h.secondGraph,
    (State.set_other _ (by omega) _).trans h.order, h.rBound, h.tBound⟩

theorem Data.lengths (h : Data s r t f) :
    (s.reg 0).length ≤ (wire r t f).length ∧ (s.reg 14).length ≤ (wire r t f).length ∧
    (s.reg 15).length ≤ (wire r t f).length := by
  simp only [h.table, h.firstGraph, h.secondGraph, wire_eq, left, right, List.length_append]
  omega

theorem candidate_field (f : Fin n → Fin n) (x : Fin n) :
    ∃ (front : List Nat) (rest : Bits), front.length = x.val+1 ∧
      candidate f = fields front ++ (Codec.nat.put ((f x).val+1) ++ rest) := by
  have h := row_field (List.ofFn f) ⟨x.val, by simp⟩ []
  simpa [candidate, Degree.rowCode, Codec.vector, Codec.via] using h

theorem Data.with_value (h : Data s r t f) {key dst : Nat} (hk : key = 2 ∨ key = 3)
    (hd : dst = 9 ∨ dst = 10) (he : s.reg dst = []) (x : Fin n)
    (hx : s.reg key = ones (x.val+1)) {g : Gate} {b : Bool} {fee : Nat}
    (hg : Holds g (s.set dst (ones ((f x).val+1))) b fee) :
    Holds (withField 0 key dst g) s b (fieldFee (wire r t f).length n n + fee) := by
  obtain ⟨front, rest, hfront, eq⟩ := candidate_field f x
  have e := holds_withField (table := 0) (key := key) (dst := dst) h.toScratch
    (by unfold external; omega) (by unfold external; omega) (by unfold external; omega)
    (by omega) (by omega) he front rest (h.table.trans eq) (by rw [hfront, hx]) hg
  exact e.mono (Nat.add_le_add_right (fieldFee_mono h.lengths.1 (by omega) (by omega)) _)

def pairCore : Gate :=
  both (either (negate (equal 9 10)) (equal 2 3))
    (agrees (adjacent 14 2 3) (adjacent 15 9 10))

def pair : Gate := withField 0 2 9 (withField 0 3 10 pairCore)

def coreCost (n len : Nat) := 2*(32*n+18) + 2*adjacencyCost n len

def pairCost (n len : Nat) := fieldFee len n n + (fieldFee len n n + coreCost n len)

theorem pairCore_spec (h : Data s r t f) (i j : Fin n) (hi : s.reg 2 = ones (i.val + 1))
    (hj : s.reg 3 = ones (j.val + 1)) (ha : s.reg 9 = ones ((f i).val+1))
    (hb : s.reg 10 = ones ((f j).val+1)) :
    Holds pairCore s (decide (PairCheck r t f i j)) (coreCost n (wire r t f).length) := by
  have va := holds_equal h.toScratch (by unfold external; omega) (by unfold external; omega) ha hb
  have vi := holds_equal h.toScratch (by unfold external; omega) (by unfold external; omega) hi hj
  have adj1 := adjacent_spec h.toSpace (table := 14) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    hi hj (right t f) h.firstGraph h.lengths.2.1 (h.rBound i)
  have adj2 := adjacent_spec h.toSpace (table := 15) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
    ha hb (candidate f) h.secondGraph h.lengths.2.2 (h.tBound (f i))
  have e := (va.negate.either vi).both (adj1.agrees adj2)
  have eq : ((!decide ((f i).val+1 = (f j).val+1) || decide (i.val+1 = j.val+1)) &&
      (decide (j ∈ r i) == decide (f j ∈ t (f i)))) = decide (PairCheck r t f i j) := by
    rw [Bool.eq_iff_iff]
    simp [PairCheck, Fin.ext_iff, imp_iff_not_or]
  rw [eq] at e
  exact e.mono (by unfold coreCost; omega)

theorem pair_spec (h : Data s r t f) (i j : Fin n) (hi : s.reg 2 = ones (i.val+1))
    (hj : s.reg 3 = ones (j.val+1)) (h9 : s.reg 9 = []) (h10 : s.reg 10 = []) :
    Holds pair s (decide (PairCheck r t f i j)) (pairCost n (wire r t f).length) := by
  apply h.with_value (Or.inl rfl) (Or.inl rfl) h9 i hi
  have u := h.set (i := 9) (by omega) (ones ((f i).val+1))
  apply u.with_value (Or.inr rfl) (Or.inr rfl) (by simp [h10]) j (by simp [hj])
  exact pairCore_spec (u.set (i := 10) (by omega) _) i j
    (by simp [hi]) (by simp [hj]) (by simp) (by simp)

end GI.RAM.Witness
