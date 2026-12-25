module

public import GIMachine.Quartic.Affine.Spectral.Table
public import GIMachine.Quartic.Affine.Factor.Operations
public import GIMachine.Quartic.Solvable.Inspect.Compare
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Entries

@[expose] public section

/-!
# Matrix arithmetic in any displayed row order

Positions are used for the diagonal test. A complete list without
repetitions also gives the bijection needed to sum a product entry.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective
open First.Image
open First.Quartic.LabelScheme (bit_eq_num bit_forall)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Algebra (ZMod (p i)) (F i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (F i)}
    {R : α → Type} {rs : ∀ i, List (R i)} {A B : ∀ i, Matrix (R i) (R i) (F i)}

variable (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (rs i).length))
    (ord : ∀ i, Listing (rs i))

private theorem by_rows {R F : Type} [Fintype R] [Field F] (l : List R)
    (h : Listing l) (A B : Matrix R R F) (r s : R) :
    (∑ j : Fin l.length, A r (l.get j) * B (l.get j) s) = (A * B) r s := by
  have onto : Function.Surjective l.get := fun a => List.mem_iff_get.mp (h.full a)
  have inj : Function.Injective l.get := fun _ _ => h.nodup.get_inj_iff.mp
  rw [Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.ofBijective l.get ⟨inj,onto⟩)
    (fun j => A r (l.get j) * B (l.get j) s) (fun a => A r a * B a s) (fun _ => rfl)

namespace Table

include v n ord

theorem constOne [∀ i, DecidableEq (R i)] :
    Table Γ b rs (fun _ => 1) := by
  apply make v n
  intro β Δ e inc r s hr hs
  obtain ⟨i,hi,ei⟩ := hr
  obtain ⟨j,hj,ej⟩ := hs
  apply (Word.iteEq hi hj (v.one.weaken inc) (v.zero.weaken inc)).congr
  intro z
  have hx : (i z).val = (j z).val ↔ r z = s z := by
    rw [← Fin.ext_iff,← (ord (e z)).nodup.get_inj_iff,ei,ej]
  simp only [Matrix.one_apply,hx]
  split <;> rfl

theorem productEntry [∀ i, Fintype (R i)] (ha : Table Γ b rs A) (hb : Table Γ b rs B)
    {r s : ∀ i, R i} (hr : At Γ rs r) (hs : At Γ rs s) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests ((A i * B i) (r i) (s i))) := by
  let m := fun i => (rs i).length
  let j := fun z : Σ i, Fin (m i) => (rs z.1).get z.2
  have hj : At (Γ.bindFin m) (fun z => rs z.1) j :=
    ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩
  have w := v.liftFin m
  have x := entry (Γ := Γ.bindFin m) (rs := fun z => rs z.1)
    (r := fun z => r z.1) (s := j) (A := fun z => A z.1)
    (ha.liftFin m) w (n.liftFin m) (hr.liftFin m) hj
  have y := entry (Γ := Γ.bindFin m) (rs := fun z => rs z.1)
    (r := j) (s := fun z => s z.1) (A := fun z => B z.1)
    (hb.liftFin m) w (n.liftFin m) hj (hs.liftFin m)
  let a := fun z : Σ i, Fin (m i) => A z.1 (r z.1) (j z)
  let c := fun z : Σ i, Fin (m i) => B z.1 (j z) (s z.1)
  have prod := w.mul a c x y
  have ans := Factor.field_sum (Γ := Γ) (n := m) v n
    (fun i t => A i (r i) ((rs i).get t) * B i ((rs i).get t) (s i)) prod
  exact ans.congr fun i => congrArg (row (Coordinates.fromBasis (b i)).tests)
    (by_rows (rs i) (ord i) (A i) (B i) (r i) (s i))

theorem mul [∀ i, Fintype (R i)] (ha : Table Γ b rs A) (hb : Table Γ b rs B) :
    Table Γ b rs (fun i => A i * B i) := by
  apply make v n
  intro β Δ e inc r s hr hs
  exact productEntry (A := fun z => A (e z)) (B := fun z => B (e z))
    (v.weaken inc) (n.weaken inc) (fun z => ord (e z)) (ha.weaken inc) (hb.weaken inc) hr hs

end Table
end GI.RAM.Quartic.Spectral

