module

public import GIMachine.Graph.Controller.Load
public import GIMachine.Graph.Controller.Lookup

@[expose] public section

/-!
# Both connected-component matrices from the original input

The block reads the order and the two supplied row lists. Its output
state gives the two membership matrices, preserves the measured degree,
and makes no calls to the string solver.
-/

namespace GI.RAM.GraphControl

open Gate

variable {n deg : ℕ} {r t : Rows n} {G H : SimpleGraph (Fin n)}

def extent (n : ℕ) := 3*(n+1)^3

def components : Program :=
  .seq Witness.setup (.seq (matrix 14 20) (matrix 15 21))

def tables (deg : ℕ) (r t : Rows n) : State :=
  ((loaded deg r t).set 20 (componentMatrix r)).set 21 (componentMatrix t)

private theorem loaded_space (hd : 22 ≤ deg) : Space (loaded deg r t) :=
  ⟨⟨loaded_empty hd (by decide) (by decide) (by decide) (by decide),
    loaded_empty hd (by decide) (by decide) (by decide) (by decide),
    loaded_empty hd (by decide) (by decide) (by decide) (by decide)⟩,
    loaded_empty hd (by decide) (by decide) (by decide) (by decide),
    loaded_empty hd (by decide) (by decide) (by decide) (by decide),
    loaded_empty hd (by decide) (by decide) (by decide) (by decide),
    loaded_empty hd (by decide) (by decide) (by decide) (by decide)⟩

theorem loaded_left (hd : 22 ≤ deg) (hr : Presents r G) (ht : Presents t H) :
    RowsAt (loaded deg r t) 14 r (extent n) := by
  refine ⟨loaded_space hd, .inl rfl, rfl, ⟨rightRows t,rfl⟩, ?_,
    fun i => by simpa using (hr i).1.length_le_card,
    loaded_empty hd (by decide) (by decide) (by decide) (by decide)⟩
  have bound := GraphEncoding.length_le (G := G) (H := H) ⟨r,t,hr,ht,rfl⟩
  rw [input_length_eq] at bound
  change (leftRows r t).length ≤ _
  rw [leftRows, List.length_append]
  exact (Nat.le_add_left _ _).trans bound

theorem loaded_right (hd : 22 ≤ deg) (hr : Presents r G) (ht : Presents t H) :
    RowsAt (loaded deg r t) 15 t (extent n) := by
  refine ⟨loaded_space hd, .inr rfl, rfl, ⟨[],by rw [List.append_nil]; rfl⟩, ?_,
    fun i => by simpa using (ht i).1.length_le_card,
    loaded_empty hd (by decide) (by decide) (by decide) (by decide)⟩
  have bound := GraphEncoding.length_le (G := G) (H := H) ⟨r,t,hr,ht,rfl⟩
  rw [input_length_eq] at bound
  exact (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans bound)

theorem matrix_pair_run (hd : 22 ≤ deg) (hr : Presents r G) (ht : Presents t H) :
    RunsTo (.seq (matrix 14 20) (matrix 15 21)) (loaded deg r t) (tables deg r t)
      (1 + matrixFee n (extent n) + matrixFee n (extent n)) := by
  let s := loaded deg r t
  have empty (j : ℕ) (hj : j = 3 ∨ j = 9 ∨ 17 ≤ j ∧ j < 22) : s.reg j = [] :=
    loaded_empty hd (by omega) (by omega) (by omega) (by omega)
  have l := matrix_run (loaded_left hd hr ht) (dst := 20) (by decide)
    (empty _ (by decide)) (empty _ (by decide)) (empty _ (by decide))
    (empty _ (by decide)) (empty _ (by decide))
  rw [empty 20 (by decide), List.append_nil] at l
  let u := s.set 20 (componentMatrix r)
  have free (j : ℕ) (hj : j = 3 ∨ j = 9 ∨ 17 ≤ j ∧ j < 22) (hne : j ≠ 20) :
      u.reg j = [] := (State.set_other _ hne _).trans (empty j hj)
  have m := matrix_run ((loaded_right hd hr ht).set (i := 20) (by omega) (componentMatrix r))
    (dst := 21) (by decide)
    (free _ (by decide) (by decide)) (free _ (by decide) (by decide))
    (free _ (by decide) (by decide)) (free _ (by decide) (by decide)) (free _ (by decide) (by decide))
  rw [free 21 (by decide) (by decide), List.append_nil] at m
  exact l.seq m

theorem components_bound (n len : ℕ) (hl : len ≤ extent n) :
    1 + Witness.setupCost n len + (1 + matrixFee n (extent n) + matrixFee n (extent n)) ≤
      512*(n+2)^8 := by
  unfold Witness.setupCost matrixFee componentFee searchFee roundsFee initFee expandFee tableFee
    testFee predecessorFee adjacencyCost containsCost allCost fieldFee extent at *
  ring_nf at *
  omega

theorem components_run (hd : 22 ≤ deg) (hr : Presents r G) (ht : Presents t H) :
    RunsTo components (start deg r t) (tables deg r t) (512*(n+2)^8) :=
  ((load_run hd hr ht).seq (matrix_pair_run hd hr ht)).mono
    (components_bound _ _ (GraphEncoding.length_le (G := G) (H := H) ⟨r,t,hr,ht,rfl⟩))

end GI.RAM.GraphControl
