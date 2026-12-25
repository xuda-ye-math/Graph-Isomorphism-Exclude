module

public import GIMachine.Quartic.Elimination.Data
public import GIMachine.Quartic.Field.Wire

@[expose] public section

/-!
# Reading the three tables carried by the iteration

A stage stores the remaining rows observed through the equation probes,
the same rows through the output probes, and the pivots kept so far
through the output probes. The counters are part of the data.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {cs ds : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))} {xs ys : ∀ a, List (V a)}

theorem count (h : Word Γ (fun a => rows (cs a) (xs a))) :
    Num Γ (fun a => (xs a).length) :=
  Coeff.rows (xs := xs) (cs := cs) (f := fun _ x c => c x) h

theorem width {x : ∀ a, V a} (h : Word Γ (fun a => row (cs a) (x a))) :
    Num Γ (fun a => (cs a).length) :=
  Coeff.width (cs := cs) (v := fun a c => c (x a)) h

theorem empty (cs : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))) :
    Word Γ (fun a => rows (cs a) []) :=
  Word.const Γ (Codec.nat.put 0)

theorem singleton {x : ∀ a, V a} (h : Word Γ (fun a => row (cs a) (x a))) :
    Word Γ (fun a => rows (cs a) [x a]) := by
  apply ((Word.const Γ (Codec.nat.put 1)).append h).congr
  intro a
  simp only [rows,row,Codec.list,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem append_rows (hx : Word Γ (fun a => rows (cs a) (xs a)))
    (hy : Word Γ (fun a => rows (cs a) (ys a))) :
    Word Γ (fun a => rows (cs a) (xs a ++ ys a)) :=
  Coeff.append_matrix (xs := xs) (ys := ys) (cs := cs) (f := fun _ x c => c x) hx hy

theorem row_at (hc : Num Γ (fun a => (cs a).length))
    (h : Word Γ (fun a => rows (cs a) (xs a)))
    {i : ∀ a, Fin (xs a).length} (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => row (cs a) ((xs a).get (i a))) :=
  Coeff.row (xs := xs) (cs := cs) (f := fun _ x c => c x) (i := i) hc h hi

theorem value_at {x : ∀ a, V a} (h : Word Γ (fun a => row (cs a) (x a)))
    {j : ∀ a, Fin (cs a).length} (hj : Num Γ (fun a => (j a).val)) :
    Coeff Γ (fun a => (cs a).get (j a) (x a)) :=
  Coeff.get (cs := cs) (v := fun a c => c (x a)) (j := j) h hj

theorem entry (hc : Num Γ (fun a => (cs a).length))
    (h : Word Γ (fun a => rows (cs a) (xs a)))
    {i : ∀ a, Fin (xs a).length} {j : ∀ a, Fin (cs a).length}
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Coeff Γ (fun a => (cs a).get (j a) ((xs a).get (i a))) :=
  value_at (row_at hc h (i := i) hi) (j := j) hj

theorem all_rows (hc : Num Γ (fun a => (cs a).length))
    (h : Word Γ (fun a => rows (cs a) (xs a))) :
    Word (Γ.bindFin fun a => (xs a).length) (fun z => row (cs z.1) ((xs z.1).get z.2)) := by
  let n := fun a => (xs a).length
  exact row_at (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (cs := fun z => cs z.1) (xs := fun z => xs z.1) (i := Sigma.snd)
    (hc.liftFin n) (h.liftFin n) (Num.finIndex Γ n)

theorem all_values {x : ∀ a, V a} (h : Word Γ (fun a => row (cs a) (x a))) :
    Coeff (Γ.bindFin fun a => (cs a).length) (fun z => (cs z.1).get z.2 (x z.1)) := by
  let n := fun a => (cs a).length
  exact value_at (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (cs := fun z => cs z.1) (x := fun z => x z.1) (j := Sigma.snd)
    (h.liftFin n) (Num.finIndex Γ n)

theorem write_row {x : ∀ a, V a} (hc : Num Γ (fun a => (cs a).length))
    (he : Coeff (Γ.bindFin fun a => (cs a).length) (fun z => (cs z.1).get z.2 (x z.1))) :
    Word Γ (fun a => row (cs a) (x a)) :=
  Coeff.write_vector (cs := cs) (v := fun a c => c (x a)) hc he

theorem map_rows {I : α → Type} {l : ∀ a, List (I a)} (f : ∀ a, I a → V a)
    (hl : Num Γ (fun a => (l a).length))
    (he : Word (Γ.bindFin fun a => (l a).length)
      (fun z => row (cs z.1) (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => rows (cs a) ((l a).map (f a))) := by
  apply (hl.put.append (First.Restrict.flatMap_word (l := l)
    (f := fun a x => row (cs a) (f a x)) hl he)).congr
  intro a
  simp only [rows,Codec.list,List.length_map,List.flatMap_map]
  rfl

theorem write_frame (hx : Word Γ (fun a => rows (cs a) (xs a)))
    (hy : Word Γ (fun a => rows (ds a) (xs a)))
    (hz : Word Γ (fun a => rows (ds a) (ys a))) :
    Word Γ (fun a => frame (cs a) (ds a) (xs a) (ys a)) :=
  First.Labels.writePair hx (First.Labels.writePair hy hz)

theorem read_frame (h : Word Γ (fun a => frame (cs a) (ds a) (xs a) (ys a))) :
    Word Γ (fun a => rows (cs a) (xs a)) ∧
    Word Γ (fun a => rows (ds a) (xs a)) ∧ Word Γ (fun a => rows (ds a) (ys a)) :=
  ⟨(First.Labels.readPair h).1,First.Labels.readPair (First.Labels.readPair h).2⟩

end GI.RAM.Quartic.Elimination
