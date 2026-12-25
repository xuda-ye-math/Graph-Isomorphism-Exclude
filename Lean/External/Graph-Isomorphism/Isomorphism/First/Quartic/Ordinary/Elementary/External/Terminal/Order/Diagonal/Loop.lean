module

public import GIMachine.Quartic.Affine.Spectral.Products

@[expose] public section

/-!
# Computing a list product of displayed matrices

The machine starts with the identity and appends the next right
factor at each step. Thus even noncommuting inputs and repeated
entries preserve the precise order of the list.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Algebra (ZMod (p i)) (F i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (F i)}
    {R : α → Type} {rs : ∀ i, List (R i)} {A B : ∀ i, Matrix (R i) (R i) (F i)}

variable (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (rs i).length))
    (ord : ∀ i, Listing (rs i))

include v n ord

theorem Table.product [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    {I : α → Type} (l : ∀ i, List (I i)) (f : ∀ i, I i → Matrix (R i) (R i) (F i))
    (hl : Num Γ (fun i => (l i).length))
    (hf : Table (Γ.bindFin fun i => (l i).length) (fun z => b z.1) (fun z => rs z.1)
      (fun z => f z.1 ((l z.1).get z.2))) :
    Table Γ b rs (fun i => ((l i).map (f i)).prod) := by
  let m := fun i => (l i).length
  let state := fun i j => (((l i).take j).map (f i)).prod
  let w := fun i j => encode (b i) (rs i) (state i j)
  let Δ := (Γ.bindFin m).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have next : Inclusion (Γ.bindFin m) Δ id := ⟨some,fun _ _ => rfl⟩
  have start : Word Γ (fun i => w i 0) := by
    apply Word.congr (Table.constOne v n ord)
    intro i
    simp [w,state]
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    apply Word.congr (Table.mul (Γ := Δ) (A := fun z => state z.1 z.2.val)
      (B := fun z => f z.1 ((l z.1).get z.2))
      (v.weaken inc) (n.weaken inc) (fun z => ord z.1)
      (Word.input Δ none) (hf.weaken next))
    intro z
    simp only [w,state,List.take_succ_eq_append_getElem z.2.isLt,List.map_append,
      List.map_singleton,List.prod_append,List.prod_singleton,List.get_eq_getElem]
  have k := probeLength v n
  have bound := (k.add (Num.const _ 1)).add (k.mul v.prime)
  apply (Word.iterateFin (v := w) start hl step bound
    (fun i j _ => Coeff.vector_length (p := p i) (probes (b i) (rs i))
      (fun x => x.2 (state i j x.1.1 x.1.2)))).congr
  intro i
  simp only [w,state,List.take_length]

end GI.RAM.Quartic.Spectral

