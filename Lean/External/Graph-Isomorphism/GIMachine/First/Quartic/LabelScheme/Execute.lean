module

public import GIMachine.First.Quartic.LabelScheme.Control

@[expose] public section

/-!
# A uniform formula for the complete fold

A tree with k leaves takes 4k − 3 transitions. The trace bound includes
the saved keys and all completed left answers. Thus iteration remains
polynomial in the three visible bounds at the root.
-/

namespace GI.RAM.First.Quartic.LabelScheme.Tree

open Formula First.Labels

universe u

variable {ι : Type u} {S : System ι}

def fuel (n : ℕ) := 4*n - 3
def unit (r : ℕ) := 4*r + 10

theorem once (q : Op ι) {x y : Bits} {b : ℕ}
    (e : (run S).src q = x) (f : (run S).dst q = y)
    (hx : x.length ≤ b) (hy : y.length ≤ b) : Path (run S) x y 1 b := by
  subst x y
  exact Path.one q hx hy

theorem execute (h : Valid S) (i : ι) {r : ℕ} (hr : ceiling S i ≤ r) (t : Bits) :
    Path (run S) (visit (S.key i) t) (back (S.answer i) t) (fuel (S.size i))
      (t.length + S.size i * unit r) := by
  induction i using (measure S.size).wf.induction generalizing t with
  | h i ih =>
    let b := t.length + S.size i * unit r
    have entry : (visit (S.key i) t).length ≤ b := by
      have hk := (h.bounds i).1.trans hr
      have hu := Nat.le_mul_of_pos_left (unit r) (h.positive i)
      rw [visit,List.length_append,Codec.nat_length,pair_length]
      unfold b unit at *
      omega
    have exit : (back (S.answer i) t).length ≤ b := by
      have hk := (h.bounds i).2.trans hr
      have hu := Nat.le_mul_of_pos_left (unit r) (h.positive i)
      rw [back,List.length_append,Codec.nat_length,pair_length]
      unfold b unit at *
      omega
    have e := h.step i
    cases he : S.branch i with
    | leaf =>
      rw [he] at e
      have eq : fuel (S.size i) = 1 := by rw [e.1]; rfl
      rw [eq]
      exact once ⟨i,true,false,[],[],[],t⟩ rfl (by simp only [run,ite_true,he,dispatch]) entry exit
    | fork p l j =>
      rw [he] at e
      have f : Fork S i p l j := e
      have sum := f.total
      have pl := h.positive l
      have pj := h.positive j
      have ll : S.size l < S.size i := by omega
      have lj : S.size j < S.size i := by omega
      have hl := f.limits.1.trans hr
      have hj := f.limits.2.trans hr
      have hp : p.length ≤ r := (Nat.le_succ _).trans
        (f.bounded.trans ((Nat.le_add_left _ _).trans hr))
      let a := save 0 p (S.key j) t
      let c := save 1 p (S.answer l) t
      have first : t.length + S.size i * unit r ≥ a.length + S.size l * unit r := by
        have hk := (h.bounds j).1.trans hj
        have hu := Nat.mul_le_mul_right (unit r) (show S.size l + 1 ≤ S.size i from ll)
        rw [Nat.add_mul,Nat.one_mul] at hu
        unfold a
        rw [save,List.length_append,Codec.nat_length,pair_length,pair_length]
        unfold unit at *
        omega
      have second : t.length + S.size i * unit r ≥ c.length + S.size j * unit r := by
        have hk := (h.bounds l).2.trans hl
        have hu := Nat.mul_le_mul_right (unit r) (show S.size j + 1 ≤ S.size i from lj)
        rw [Nat.add_mul,Nat.one_mul] at hu
        unfold c
        rw [save,List.length_append,Codec.nat_length,pair_length,pair_length]
        unfold unit at *
        omega
      have left := (ih l ll hl a).raise first
      have right := (ih j lj hj c).raise second
      have start := once (S := S) ⟨i,true,false,[],[],[],t⟩ rfl
        (by simp only [run,ite_true,he,dispatch]; rfl) entry left.bounds.1
      have mid := once (S := S) ⟨i,false,true,p,S.key j,S.answer l,t⟩
        rfl rfl left.bounds.2 right.bounds.1
      have stop := once (S := S) ⟨i,false,false,p,S.answer l,S.answer j,t⟩
        rfl (by rw [f.output]; rfl) right.bounds.2 exit
      rw [show fuel (S.size i) =
        1 + fuel (S.size l) + 1 + fuel (S.size j) + 1 by unfold fuel; omega]
      exact ((((start.append left).append mid).append right).append stop)

theorem compute {α : Type} {Γ : Context α} (h : Valid S) (hs : Ready S) (e : α → ι)
    (key : Word Γ (fun i => S.key (e i))) (size : Num Γ (fun i => S.size (e i)))
    (wt : Num Γ (fun i => S.weight (e i))) (room : Num Γ (fun i => S.room (e i))) :
    Word Γ (fun i => S.answer (e i)) := by
  have r := (((Num.const Γ 2).mul wt).mul room).add room
  have cost := ((Num.const Γ 4).mul r).add (Num.const Γ 10)
  have clock := ((Num.const Γ 4).mul size).sub (Num.const Γ 3)
  have cap := (Num.const Γ 0).add (size.mul cost)
  have out := Path.compute (step hs) (fun i => execute h (e i) le_rfl [])
    (visit_word key (Word.const Γ [])) clock cap
  exact (readPair (readNat out).2).1

end GI.RAM.First.Quartic.LabelScheme.Tree
