module

public import GIE.Machine.For
public import GIE.Machine.Records

@[expose] public section

/-! # Collecting a polynomially or quasipolynomially bounded list of replies -/

namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

universe u v

theorem flatMap_length_le {A : Type u} (l : List A) (f : A → Bits) {n : ℕ}
    (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length*n := by
  rw [List.length_flatMap]
  have g := (l.map (fun a => (f a).length)).sum_le_length_nsmul n (by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact h x hx)
  rwa [List.length_map,smul_eq_mul] at g

variable {ι : Type u} {x : ι → Bits} {d m N : ι → ℕ} {k : ℕ}

def indexed (x : ι → Bits) (m : ι → ℕ) (z : Positions m) := atIndex (x z.1) z.2.val

theorem indexed_paid (hm : Paid N d m) (hx : Paid N d (fun i => (x i).length)) :
    Paid (fun z : Positions m => N z.1) (fun z => d z.1)
      (fun z => (indexed x m z).length) := by
  apply (pull_paid (hm.add hx) (fun z : Positions m => z.1)).mono
  intro z
  rw [indexed,atIndex,List.length_append,Codec.nat_length]
  exact Nat.add_le_add_right z.2.isLt _

variable {A : ι → Type v} {l : ∀ i, List (A i)} {f : ∀ i, A i → Bits}

abbrev Entries (l : ∀ i, List (A i)) := Positions fun i => (l i).length

theorem paid_flatMap (hm : Paid N d (fun i => (l i).length))
    (h : Paid (fun z : Entries l => N z.1) (fun z => d z.1)
      (fun z => (f z.1 ((l z.1).get z.2)).length)) :
    Paid N d (fun i => ((l i).flatMap (f i)).length) := by
  obtain ⟨a,b,hb⟩ := h
  have hh : Paid N d (fun i => LogSquaredBudget a b (N i) (d i)) :=
    ⟨a,b,fun _ => le_rfl⟩
  apply (hm.mul hh).mono
  intro i
  apply flatMap_length_le
  intro y hy
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  exact hb ⟨i,j⟩

theorem Routine.flatMap (hn : Count x (fun i => (l i).length))
    (h : Routine (k+2) (fun z : Entries l => d z.1) (indexed x _)
      (fun z => f z.1 ((l z.1).get z.2))) :
    Routine k d x (fun i => (l i).flatMap (f i)) := by
  let s i j := ((l i).take j).flatMap (f i)
  let m i := (l i).length
  let N i := (x i).length
  have hm : Paid N d m := hn.paid (.input _ _)
  have hp := indexed_paid hm (Paid.input N d) (x := x)
  have width := paid_flatMap (l := l) (f := f) hm (output_paid (h.cost hp) hp)
  have hs : Limited N d m s :=
    limited width (fun i j _ => ((List.take_sublist j (l i)).flatMap (f i)).length_le)
  apply Routine.congr (y := fun i => s i (m i)) _ (fun i => by simp [s,m])
  refine Routine.loop hn (fun _ _ => (Word.const _ []).congr (fun _ => by simp [s])) hs ?_
  refine (h.call (fun z => s z.1 z.2.val) ?_ ?_).post ?_
  · exact fun _ a => (readStage a).2.2
  · intro α Γ e a
    obtain ⟨hj,hx,_⟩ := readStage a
    exact hj.put.append hx
  · intro α Γ e a
    obtain ⟨hw,hy⟩ := readPair a
    apply (hw.append hy).congr
    intro i
    simp only [s,List.take_succ_eq_append_getElem (e i).2.isLt,
      List.flatMap_append,List.flatMap_singleton,List.get_eq_getElem]

theorem Routine.collect {B : ι → Type} {r : ∀ i, List (B i)} {code : ∀ i, B i → Bits}
    (hn : Count x (fun i => (r i).length))
    (h : Routine (k+3) (fun z : Entries r => d z.1) (indexed x _)
      (fun z => code z.1 ((r z.1).get z.2))) :
    Routine k d x (fun i => Wire.records (code i) (r i)) := by
  have framed : Routine (k+1) d x (fun i => (r i).flatMap (frame ∘ code i)) :=
    Routine.flatMap (f := fun i => frame ∘ code i) hn
      (h.post (fun _ hw => hw.length.put.append hw))
  exact (framed.call (z := x) x (Transform.refl x) (Transform.refl x)).post (fun e h =>
    (hn e (readPair h).1).put.append (readPair h).2)

end GIE.Machine
