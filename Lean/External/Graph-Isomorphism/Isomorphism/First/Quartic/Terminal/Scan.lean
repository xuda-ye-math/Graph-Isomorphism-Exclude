module

public import Isomorphism.First.Quartic.Terminal.Size
public import Isomorphism.First.Quartic.LabelCells.Frame

@[expose] public section

/-!
# A left-to-right scan of a variable number of independent trials

The accumulated string stores the actual outputs in forward order.
No padding or restriction on the result lengths is required. The
compiled body has a uniform polynomial bound on the size of a result.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Run

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula

universe u

namespace Scan

variable {ι : Type u} {α : Type} {Γ : Context α} {A : Type}
    {j m : α → ℕ} {x z y : α → Bits}

def tape (j m : ℕ) (x z : Bits) := Codec.nat.put j ++ (Codec.nat.put m ++ pair x z)

theorem tape_length (j m : ℕ) (x z : Bits) :
    (tape j m x z).length = j + m + 2*x.length + z.length + 3 := by
  simp only [tape,List.length_append,Codec.nat_length,pair_length]
  omega

theorem read (h : Word Γ (fun i => tape (j i) (m i) (x i) (z i))) :
    Num Γ j ∧ Num Γ m ∧ Word Γ x ∧ Word Γ z := by
  have p := readNat h
  have q := readNat p.2
  exact ⟨p.1,q.1,readPair q.2⟩

theorem write (hj : Num Γ j) (hm : Num Γ m) (hx : Word Γ x) (hz : Word Γ z) :
    Word Γ (fun i => tape (j i) (m i) (x i) (z i)) :=
  hj.put.append (hm.put.append (writePair hx hz))

theorem flagged (hj : Num Γ j) (hm : Num Γ m) (hy : Word Γ y) :
    Word Γ (fun i => decide (j i < m i) :: y i) := by
  apply ((Word.iteLt hj hm (Word.bit _ true) (Word.bit _ false)).append hy).congr
  intro i
  by_cases h : j i < m i <;> simp [h]

def pad (n : ℕ) (v : Fin n → List A) (j : ℕ) : List A :=
  if h : j < n then v ⟨j,h⟩ else []

theorem unpad (n : ℕ) (v : Fin n → List A) :
    (List.range n).flatMap (pad n v) = (List.finRange n).flatMap v := by
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intros
    simp
  rw [← e,List.flatMap_map]
  simp only [pad,dite_eq_left (Fin.isLt _)]

theorem start (m : ι → ℕ) (x : ι → Bits) :
    Transform (fun i => Codec.nat.put (m i) ++ x i)
      (fun i => decide (0 < m i) :: tape 0 (m i) (x i) []) := by
  intro _ Γ _ h
  obtain ⟨hm,hx⟩ := readNat h
  exact flagged (Num.const Γ 0) hm (write (Num.const Γ 0) hm hx (Word.const _ []))

theorem send (m j : ι → ℕ) (x z : ι → Bits) :
    Transform (fun i => tape (j i) (m i) (x i) (z i))
      (fun i => pair (tape (j i) (m i) (x i) (z i)) (Codec.nat.put (j i) ++ x i)) := by
  intro _ _ _ h
  obtain ⟨hj,_,hx,_⟩ := read h
  exact writePair h (hj.put.append hx)

theorem receive (m j : ι → ℕ) (x z y : ι → Bits) :
    Transform (fun i => pair (tape (j i) (m i) (x i) (z i)) (y i))
      (fun i => decide (j i + 1 < m i) :: tape (j i+1) (m i) (x i) (z i ++ y i)) := by
  intro _ _ _ h
  obtain ⟨ht,hy⟩ := readPair h
  obtain ⟨hj,hm,hx,hz⟩ := read ht
  have hj' := hj.add (Num.const _ 1)
  exact flagged hj' hm (write hj' hm hx (hz.append hy))

end Scan

end GI.Graph.FirstPlans.Frame.Layers.Active.Run
