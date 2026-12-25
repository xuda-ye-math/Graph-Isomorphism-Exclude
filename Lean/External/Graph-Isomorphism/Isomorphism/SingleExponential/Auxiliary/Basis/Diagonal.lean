module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Cartesian
public import Isomorphism.SingleExponential.Auxiliary.Basis.Copies

@[expose] public section

/-!
# Diagonal graphs in the displayed quotient

The two coefficients act on separate coordinates of the quotient.
The unit test uses the product of the original coefficient algebras,
so its witnesses are already units before reduction.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Residue.Diagonal

namespace Graph

section

variable {p n m l : ℕ} [Fact p.Prime]
    {A B W : Type} [Ring A] [Algebra (ZMod p) A] [Ring B] [Algebra (ZMod p) B]
    [Ring W] [Algebra (ZMod p) W]
    (f : A →ₐ[ZMod p] W) (g : B →ₐ[ZMod p] W)
    (w : Basis (Fin l) (ZMod p) W) (a : Basis (Fin n) (ZMod p) A)
    (b : Basis (Fin m) (ZMod p) B) (z : W)

def job : UnitRAM.Job where
  p := p
  V := W × W
  A := (A × B)ᵐᵒᵖ
  m := n+m
  n := l+l
  a := (productBasis a b).map (opLinearEquiv (ZMod p))
  b := productBasis w w
  ρ := action f g
  rs := rows w 1
  ts := rows w z

theorem reply : (job f g w a b z).reply =
    unitCode (productBasis a b) (choose f g (Double.Base.prime p) w a b z) := by
  let d := productBasis a b
  have eq : ∀ (o : Option (A × B)ᵐᵒᵖ) (h : ∀ u ∈ o, IsUnit u),
      Elimination.result (axes (d.map (opLinearEquiv (ZMod p)))).tests o =
      unitCode d (o.pmap (p := IsUnit) (fun u hu => withInverse d u.unop hu.unop) h) := by
    rintro (_|u) _
    · rfl
    exact congrArg (List.cons true) (unop_vector d u)
  exact eq (search f g (Double.Base.prime p) w a b z) _

end

variable {α : Type} {Γ : Formula.Context α} {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {A B : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Ring (B i)] [∀ i, Algebra (ZMod (p i)) (B i)]
    {a : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (B i)}
    {l : α → ℕ} {W : α → Type} [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W i)}
    (h : Nonunit.Visible Γ w)
include h

theorem lines {z : ∀ i, W i} (hz : Word Γ (fun i => vector (w i) (z i))) :
    Word Γ (fun i => matrix (productBasis (w i) (w i)) (rows (w i) (z i))) := by
  have t : Shown Γ w := ⟨h.prime,h.size⟩
  apply t.collect (fun i => productBasis (w i) (w i)) (fun i => line (ZMod (p i)) (z i))
  have e := (t.liftFin l).entry Sigma.snd (Num.finIndex Γ l)
  exact paired e ((h.liftFin l).mul _ _ e (hz.liftFin l))

variable {f : ∀ i, A i →ₐ[ZMod (p i)] W i} {g : ∀ i, B i →ₐ[ZMod (p i)] W i}
    (ha : Nonunit.Visible Γ a) (hb : Nonunit.Visible Γ b)
    (hf : Map Γ a w (fun i => (f i).toLinearMap))
    (hg : Map Γ b w (fun i => (g i).toLinearMap))
    {z : ∀ i, W i} (hz : Word Γ (fun i => vector (w i) (z i)))
include ha hb hf hg hz

theorem input : UnitRAM.Input Γ
    (fun i => job (f i) (g i) (w i) (a i) (b i) (z i)) := by
  have c := opposite (productRing ha hb)
  refine ⟨c,h.size.add h.size,lines h h.one,lines h hz,?_⟩
  intro β Δ e k he u v hu hv
  have inc : Inclusion Γ Δ e := ⟨k,he⟩
  change ∀ i, (A (e i) × B (e i))ᵐᵒᵖ at u
  have t := ((hf.product hg).weaken inc).apply (fun i => (u i).unop)
    (hu.congr fun i => unop_vector (productBasis (a (e i)) (b (e i))) (u i))
  exact ((productRing h h).weaken inc).mul v _ hv t

theorem solve : Word Γ (fun i => unitCode (productBasis (a i) (b i))
    (choose (f i) (g i) (Double.Base.prime (p i)) (w i) (a i) (b i) (z i))) :=
  (UnitRAM.serves (input h ha hb hf hg hz)).congr fun i =>
    reply (f i) (g i) (w i) (a i) (b i) (z i)

end Graph

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
