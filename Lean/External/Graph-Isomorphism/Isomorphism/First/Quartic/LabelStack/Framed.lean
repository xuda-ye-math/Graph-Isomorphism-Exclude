module

public import GIMachine.First.Quartic.LabelStack.Queue
public import Isomorphism.First.Quartic.Terminal.Scan

@[expose] public section

/-!
# Compiling the ordered scan of framed jobs

Every invocation sees exactly one unframed job. The scanner restores
the unvisited suffix and appends the framed reply to the previous
responses in their original order. No job count is supplied on input.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Run

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

universe v

namespace Framed

variable {I : Type}

def tape (x y : I → Bits) (jobs : List I) (j : ℕ) :=
  pair (frames y (jobs.take j)) (frames x (jobs.drop j))

theorem open_tape (x y : I → Bits) (jobs : List I) (j : Fin jobs.length) :
    tape x y jobs j.val =
      pair (frames y (jobs.take j.val)) (pair (x (jobs.get j)) (frames x (jobs.drop (j.val+1)))) := by
  rw [tape,List.drop_eq_getElem_cons j.isLt,frames_cons,List.get_eq_getElem]

theorem close_tape (x y : I → Bits) (jobs : List I) (j : Fin jobs.length) :
    tape x y jobs (j.val+1) =
      pair (frames y (jobs.take j.val) ++ Driver.frame (y (jobs.get j)))
        (frames x (jobs.drop (j.val+1))) := by
  rw [tape,List.take_succ_eq_append_getElem j.isLt,frames_append,List.get_eq_getElem]
  simp only [frames,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem drop_flag_eq (x : I → Bits) (jobs : List I) (j : ℕ) :
    decide (0 < (frames x (jobs.drop j)).length) = decide (j < jobs.length) := by
  apply decide_eq_decide.mpr
  rw [frames_positive,List.length_drop]
  omega

theorem bound (x y : I → Bits) (jobs : List I) (j n m : ℕ)
    (hx : (frames x jobs).length ≤ n) (h : ∀ i ∈ jobs, (y i).length ≤ m) :
    (tape x y jobs j).length ≤ 2 * (n * (2*m+1)) + 1 + n := by
  have len := (frames_count x jobs).trans hx
  have hy := frames_bound y (jobs.take j) m (fun i hi => h i (List.mem_of_mem_take hi))
  rw [tape,pair_length]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (hy.trans (Nat.mul_le_mul_right _ (by rw [List.length_take];omega)))) _)
    ((frames_drop x jobs j).trans hx)

variable {ι : Type v} {B : ι → Base} {I : ι → Type} (jobs : ∀ i, List (I i))
    (x y : ∀ i, I i → Bits) (log : ∀ i, I i → List (B i).Request)

abbrev Items := Σ i, {a // a ∈ jobs i}

theorem steps (h : Run (fun a : Items jobs => B a.1)
      (fun a => x a.1 a.2.val) (fun a => y a.1 a.2.val) (fun a => log a.1 a.2.val)) :
    Run (fun a : Σ i, Fin (jobs i).length => B a.1)
      (fun a => tape (x a.1) (y a.1) (jobs a.1) a.2.val)
      (fun a => decide (a.2.val+1 < (jobs a.1).length) ::
        tape (x a.1) (y a.1) (jobs a.1) (a.2.val+1))
      (fun a => Scan.pad (jobs a.1).length (fun j => log a.1 ((jobs a.1).get j)) a.2.val) := by
  let point : (Σ i, Fin (jobs i).length) → Items jobs :=
    fun a => ⟨a.1, (jobs a.1).get a.2, List.get_mem _ _⟩
  let acc := fun a : Σ i, Fin (jobs i).length => frames (y a.1) ((jobs a.1).take a.2.val)
  let rest := fun a : Σ i, Fin (jobs i).length => frames (x a.1) ((jobs a.1).drop (a.2.val+1))
  have run := (h.pull point).withSuffix (fun a => pair (acc a) (rest a))
  have left := run.after (x := fun a => tape (x a.1) (y a.1) (jobs a.1) a.2.val)
    (by
      intro _ _ e hi
      exact send (hi.congr (fun _ => open_tape ..)))
  apply Run.congr (m := _) (left.before (z := fun a => decide (0 < (rest a).length) ::
    pair (acc a ++ Driver.frame (y a.1 ((jobs a.1).get a.2))) (rest a)) (by
      intro _ _ e hi
      exact Scan.flagged (Num.const _ 0) (readPair (readPair hi).1).2.length (receive hi)))
  · intro; rfl
  · intro a
    unfold rest acc
    rw [drop_flag_eq,close_tape]
  · intro a
    simp only [Scan.pad,dite_eq_left a.2.isLt]
    rfl

end Framed


open Framed

variable {ι : Type v} {B : ι → Base} {I : ι → Type} (jobs : ∀ i, List (I i))
    (x y : ∀ i, I i → Bits) (log : ∀ i, I i → List (B i).Request)

theorem framed (h : Run (fun a : Items jobs => B a.1)
      (fun a => x a.1 a.2.val) (fun a => y a.1 a.2.val) (fun a => log a.1 a.2.val)) :
    Run B (fun i => frames (x i) (jobs i))
      (fun i => frames (y i) (jobs i)) (fun i => (jobs i).flatMap (log i)) := by
  obtain ⟨f,hf,hsize⟩ := h.length
  have hp := (((Poly.const 2).mul (Poly.input.mul
    (((Poly.const 2).mul hf).add (Poly.const 1)))).add (Poly.const 1)).add Poly.input
  have scan := iterate (B := B) (fun i => (jobs i).length) (fun i => tape (x i) (y i) (jobs i))
    (fun i => Scan.pad (jobs i).length (fun j => log i ((jobs i).get j)))
    (steps jobs x y log h) hp (by
      intro i n hn hx
      have hlen : (frames (x i) (jobs i)).length ≤ n := by
        simp only [tape,pair_length,List.drop_zero] at hx
        omega
      have hc := (frames_count _ _).trans hlen
      refine ⟨by omega,fun j _ => bound _ _ _ _ _ _ hlen (fun a ha => ?_)⟩
      exact hsize ⟨i,a,ha⟩ n hn ((frames_member _ _ a ha).trans hlen))
  have init : Transform (fun i => frames (x i) (jobs i))
      (fun i => decide (0 < (jobs i).length) :: tape (x i) (y i) (jobs i) 0) := by
    intro _ _ e hu
    apply (Scan.flagged (Num.const _ 0) hu.length (writePair (Word.const _ []) hu)).congr
    intro i
    simp only [tape,List.take_zero,List.drop_zero]
    rw [decide_eq_decide.mpr (frames_positive _ _)]
    rfl
  have final : Transform (fun i => tape (x i) (y i) (jobs i) (jobs i).length)
      (fun i => frames (y i) (jobs i)) := by
    intro _ _ e hu
    exact (readPair hu).1.congr (fun i => by simp)
  apply ((scan.after init).before final).congr (fun _ => rfl) (fun _ => rfl)
  intro i
  rw [Scan.unpad,← List.flatMap_map,List.map_get_finRange]

end GI.Graph.FirstPlans.Frame.Layers.Active.Run
