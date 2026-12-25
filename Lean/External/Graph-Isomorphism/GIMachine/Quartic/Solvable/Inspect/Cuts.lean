module

public import GIMachine.Quartic.Solvable.Inspect.Visible

@[expose] public section

/-!
# Prime-field cuts in nested list order

The outer scan visits the current summands. For each one enumerate
all scalar residues in order and evaluate the splitting polynomial.
The packed concatenation preserves zeroes and duplicates until the
following cleanup pass.
-/

namespace GI.RAM.Quartic.Inspect

open Formula GI.FiniteAlgebra Elimination

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]

theorem collect {V I : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (cs : ∀ i, List (V i →ₗ[ZMod (p i)] ZMod (p i)))
    (l : ∀ i, List (I i)) (f : ∀ i, I i → List (V i))
    (hl : Num Γ (fun i => (l i).length))
    (hs : Word (Γ.bindFin fun i => (l i).length)
      (fun z => rows (cs z.1) (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun i => rows (cs i) ((l i).flatMap (f i))) := by
  have len : Num Γ (fun i => ((l i).flatMap (f i)).length) := by
    apply (Num.sumFin hl (f := fun i j => (f i ((l i).get j)).length) (count hs)).congr
    intro i
    rw [List.length_flatMap,← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (l i) (fun x => (f i x).length))
  let body := fun i x => (f i x).flatMap (row (cs i))
  have items : Word (Γ.bindFin fun i => (l i).length)
      (fun z => body z.1 ((l z.1).get z.2)) := by
    apply (hs.afterFields (Num.const _ 1)).congr
    intro z
    simp only [rows,Codec.list,First.Restrict.after_one,List.flatMap_map]
    rfl
  apply (len.put.append (First.Restrict.flatMap_word (l := l) (f := body) hl items)).congr
  intro i
  simp only [rows,Codec.list,List.length_map,List.flatMap_map,List.flatMap_assoc]
  rfl

namespace Visible

variable {A : α → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {a : ∀ i, Coordinates (ZMod (p i)) (A i)} (h : Visible Γ a)

include h

theorem split (x : ∀ i, A i) (hx : Word Γ (fun i => row (a i).tests (x i)))
    {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun i => row (a i).tests (cut (p i) (x i) (k i))) := by
  let y := fun i => x i - algebraMap (ZMod (p i)) (A i) (k i)
  have u := h.power y (sub_row h.prime hx (h.scalar hk)) (h.prime.sub (Num.const _ 1))
  exact sub_row h.prime h.one u

theorem cuts (x y : ∀ i, A i) (hx : Word Γ (fun i => row (a i).tests (x i)))
    (hy : Word Γ (fun i => row (a i).tests (y i))) :
    Word Γ (fun i => rows (a i).tests (Solvable.cuts (p i) (x i) (y i))) := by
  let l := fun i => List.range (p i)
  let n := fun i => (l i).length
  have len : Num Γ n := h.prime.congr (fun _ => List.length_range.symm)
  apply map_rows (l := l) (cs := fun i => (a i).tests)
    (fun i k => cut (p i) (x i) k * y i) len
  have k : Num (Γ.bindFin n) (fun z => (l z.1).get z.2) := by
    apply (Num.finIndex Γ n).congr
    intro z
    rw [List.get_eq_getElem,List.getElem_range]
  have b := h.liftFin n
  exact b.mul (fun z => cut (p z.1) (x z.1) ((l z.1).get z.2)) (fun z => y z.1)
    (b.split (fun z => x z.1) (hx.liftFin n) k) (hy.liftFin n)

theorem candidates (x : ∀ i, A i) (xs : ∀ i, List (A i))
    (hx : Word Γ (fun i => row (a i).tests (x i)))
    (hs : Word Γ (fun i => rows (a i).tests (xs i))) :
    Word Γ (fun i => rows (a i).tests ((xs i).flatMap (Solvable.cuts (p i) (x i)))) := by
  let n := fun i => (xs i).length
  have items := all_rows (p := p) (V := A) (cs := fun i => (a i).tests) (xs := xs) h.width hs
  have blocks := (h.liftFin n).cuts (fun z => x z.1) (fun z => (xs z.1).get z.2)
    (hx.liftFin n) items
  exact collect (p := p) (V := A) (I := A) (fun i => (a i).tests) xs
    (fun i => Solvable.cuts (p i) (x i)) (count hs) blocks

end Visible
end GI.RAM.Quartic.Inspect
