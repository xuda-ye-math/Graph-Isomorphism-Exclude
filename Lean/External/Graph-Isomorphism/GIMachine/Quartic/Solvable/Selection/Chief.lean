module

public import GIMachine.Quartic.Solvable.Selection.Cosets
public import GIMachine.Quartic.Solvable.Selection.Pick

@[expose] public section

/-!
# Selecting the first minimal chief section

Each coset representative gives a candidate by normal closure.
The inner comparison scans every candidate again under the same
generator names and order as the outer scan.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open GI.RAM.First.Affine.Chart GI.Position.Batches

variable {a d : ∀ i, List (F i).N.G}

theorem representatives (h : Data Γ F) (ha : Gens Γ F a) (hd : Gens Γ F d)
    (hi : ∀ i, (listGroup (a i)).relIndex (listGroup (d i)) ≤ (F i).N.dimension ^ 2) :
    Gens Γ F (fun i => (F i).N.representatives (a i) (d i)) := by
  let K := fun i => (listGroup (a i)).subgroupOf (listGroup (d i))
  let R := fun i => (F i).restrict (d i)
  let f := fun i => (R i).act
  have hm : Seed.Matches Γ (fun i => cosets (K i)) (fun _ => QuotientGroup.mk 1) f := by
    intro β Δ e port hp x y hx hy
    have hn := h.degree.pull e port hp
    have test := PermList.member (ha.pull e port hp) (hx.mul (hy.inv hn) hn) hn
    apply test.congr
    intro z
    change bit ((F (e z)).act (x z).val * ((F (e z)).act (y z).val)⁻¹ ∈
      listGroup ((a (e z)).map (F (e z)).act)) = _
    rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem (F (e z)).faithful]
    exact congrArg bit (propext (cosets_iff (K (e z)) (x z) (y z)).symm)
  have hb : Num Γ (fun i => (F i).N.dimension ^ 2) :=
    (h.dimension.mul h.dimension).congr (fun _ => (pow_two _).symm)
  apply Gens.project (l := d)
  exact tails_word K f (fun i => (R i).N.gens) (fun i => (F i).N.layerTest (a i) (d i))
    (fun i => (F i).N.layerTest_iff (a i) (d i)) h.degree hb hd.restricted hi hm

theorem candidate (h : Data Γ F) (ha : Gens Γ F a)
    (x : ∀ i, (F i).N.G) (hx : Scan.Table Γ (fun i => (F i).act (x i))) :
    Gens Γ F (fun i => (F i).N.candidate (a i) (x i)) :=
  (ha.append ((generators h).normal (Gens.single (x := x) hx) h.degree)).compact h.degree

structure Batch (Γ : Context α) (F : α → Frame) (xs : ∀ i, List (List (F i).N.G)) : Prop where
  count : Num Γ (fun i => (xs i).length)
  entry : Gens (Γ.bindFin fun i => (xs i).length) (fun z => F z.1) (fun z => (xs z.1).get z.2)

variable {xs : ∀ i, List (List (F i).N.G)}

theorem Batch.liftFin (b : Batch Γ F xs) (m : α → ℕ) :
    Batch (Γ.bindFin m) (fun z => F z.1) (fun z => xs z.1) := by
  refine ⟨b.count.liftFin m,?_⟩
  let Δ := (Γ.bindFin m).bindFin (fun z => (xs z.1).length)
  let e := fun z : Σ w : Σ i, Fin (m i), Fin (xs w.1).length =>
    (⟨z.1.1,z.2⟩ : Σ i, Fin (xs i).length)
  exact b.entry.pull (Δ := Δ) e (Option.map some) (by intro j z; cases j <;> rfl)

theorem trials (h : Data Γ F) (ha : Gens Γ F a) (hd : Gens Γ F d)
    (hi : ∀ i, (listGroup (a i)).relIndex (listGroup (d i)) ≤ (F i).N.dimension ^ 2) :
    Batch Γ F (fun i => (F i).N.trials (a i) (d i)) := by
  let xs := fun i => (F i).N.trials (a i) (d i)
  let r := fun i => (F i).N.representatives (a i) (d i)
  let n := fun i => (xs i).length
  have g := representatives h ha hd hi
  have sz (i : α) : n i = (r i).length := List.length_map _
  let idx := fun z : Σ i, Fin (n i) =>
    (⟨z.1,⟨z.2.val,(sz z.1) ▸ z.2.isLt⟩⟩ : Σ i, Fin (r i).length)
  have entry : Scan.Table (Γ.bindFin n) (fun z => (F z.1).act ((r z.1).get (idx z).2)) :=
    Word.pull (g.entry h.degree) idx id (by intro j z; cases j <;> rfl)
  refine ⟨g.count.congr (fun i => (sz i).symm),?_⟩
  apply Word.congr (candidate (h.liftFin n) (ha.liftFin n) _ entry)
  intro z
  simp only [Dispatch.Frame.trials,List.get_eq_getElem,List.getElem_map,r,idx]

theorem least (h : Data Γ F) (ha : Gens Γ F a) (b : Batch Γ F xs) (hd : Gens Γ F d) :
    Num Γ (fun i => bit ((F i).N.leastTest (a i) (xs i) (d i) = true)) := by
  let n := fun i => (xs i).length
  have e := b.entry
  have k := h.degree.liftFin n
  refine test_and (test_not (ha.contains hd h.degree)) ?_
  refine all xs (fun i t => (F i).N.contains (a i) t || !(F i).N.contains (d i) t ||
    (F i).N.contains t (d i)) b.count ?_
  exact test_or (test_or ((ha.liftFin n).contains e k)
    (test_not ((hd.liftFin n).contains e k))) (e.contains (hd.liftFin n) k)

theorem chiefRows (h : Data Γ F) (ha : Gens Γ F a) (hd : Gens Γ F d)
    (hi : ∀ i, (listGroup (a i)).relIndex (listGroup (d i)) ≤ (F i).N.dimension ^ 2) :
    Gens Γ F (fun i => (F i).N.chiefRows (a i) (d i)) := by
  let xs := fun i => (F i).N.trials (a i) (d i)
  let n := fun i => (xs i).length
  let p := fun i => (F i).N.leastTest (a i) (xs i)
  have b := trials h ha hd hi
  have test := least (h.liftFin n) (ha.liftFin n) (b.liftFin n) b.entry
  apply Word.congr (pick xs p (fun i => (F i).groupWord)
    b.count test b.entry (PermList.empty (fun i => (F i).n)))
  intro i
  change (((xs i).find? (p i)).map (F i).groupWord).getD _ =
    (F i).groupWord (((xs i).find? (p i)).getD [])
  cases (xs i).find? (p i) <;> rfl

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
