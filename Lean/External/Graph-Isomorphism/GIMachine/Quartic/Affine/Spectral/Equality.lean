module

public import GIMachine.Quartic.Affine.Spectral.Products

@[expose] public section

/-!
# Equality of two matrices with complete row listings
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

namespace Table

include v n ord

theorem equal (ha : Table Γ b rs A) (hb : Table Γ b rs B) :
    Num Γ (fun i => bit (A i = B i)) := by
  let l := fun i => rs i ×ˢ rs i
  let m := fun i => (l i).length
  let j := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have hj : At (Γ.bindFin m) (fun z => l z.1) j :=
    ⟨Sigma.snd,Num.finIndex Γ m,fun _ => rfl⟩
  obtain ⟨hr,hs⟩ := hj.parts (n.liftFin m)
  have w := v.liftFin m
  have x := entry (Γ := Γ.bindFin m) (rs := fun z => rs z.1)
    (r := fun z => (j z).1) (s := fun z => (j z).2) (A := fun z => A z.1)
    (ha.liftFin m) w (n.liftFin m) hr hs
  have y := entry (Γ := Γ.bindFin m) (rs := fun z => rs z.1)
    (r := fun z => (j z).1) (s := fun z => (j z).2) (A := fun z => B z.1)
    (hb.liftFin m) w (n.liftFin m) hr hs
  let test := fun i (a : Fin (m i)) =>
    A i ((l i).get a).1 ((l i).get a).2 = B i ((l i).get a).1 ((l i).get a).2
  have t := Inspect.equal (Γ := Γ.bindFin m) (fun z => Coordinates.fromBasis (b z.1))
    (fun z => A z.1 (j z).1 (j z).2) (fun z => B z.1 (j z).1 (j z).2) x y
  apply (bit_forall (q := test) (productLength n n) t).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · intro h
    ext r s
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp
      (List.mem_product.mpr ⟨(ord i).full r,(ord i).full s⟩)
    have z := h k
    unfold test l at z
    rwa [hk] at z
  · intro h k
    simp only [test,h]

end Table
end GI.RAM.Quartic.Spectral

