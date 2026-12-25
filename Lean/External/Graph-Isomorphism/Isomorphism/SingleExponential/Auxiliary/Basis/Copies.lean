module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Correction
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Solver
public import GIReduce.Position.Batches.SpanTest

@[expose] public section

/-!
# Alignment by a unit of a visible row algebra

Apply the actual matrix at the supplied label to each source row.
The two-copy test receives the opposite coefficient algebra and the
same ordered basis. Its reply agrees with the unit-valued correction.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

section

variable {p n m : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {C : Subalgebra (ZMod p) (RowEnd (ZMod p) V)}
    (b : Basis (Fin n) (ZMod p) V) (a : Basis (Fin m) (ZMod p) C)

def copies (l r : List V) : UnitRAM.Job where
  p := p
  V := V
  A := Cᵐᵒᵖ
  m := m
  n := n
  a := a.map (opLinearEquiv (ZMod p))
  b := b
  ρ := GI.Position.Batches.Context.coeffAction (ZMod p) C V
  rs := l
  ts := r

theorem copies_eq {G : Type} [Group G] (D : GI.Position.Batches.Context (ZMod p) G V C)
    (l r : List V) (g : G) :
    (copies b a (D.movedRows l g) r).reply =
      unitCode a (D.correction (Double.Base.prime p) a b l r g) := by
  let q := D.rawCorrection (Double.Base.prime p) a b l r g
  have eq : ∀ (o : Option Cᵐᵒᵖ) (h : ∀ u ∈ o, IsUnit u),
      Elimination.result (axes (a.map (opLinearEquiv (ZMod p)))).tests o =
      unitCode a (o.pmap (p := IsUnit) (fun u hu => withInverse a u.unop hu.unop) h) := by
    rintro (_|u) _
    · rfl
    exact congrArg (List.cons true) (unop_vector a u)
  exact eq q _

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {m : α → ℕ} {C : ∀ i, Subalgebra (ZMod (p i)) (RowEnd (ZMod (p i)) (V i))}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}

theorem Shown.map_rows (h : Shown Γ b) (l : ∀ i, List (V i))
    (hl : Word Γ (fun i => matrix (b i) (l i)))
    (T : ∀ i, RowEnd (ZMod (p i)) (V i))
    (ht : Word Γ (fun i => vector (rowEndBasis (b i)) (T i))) :
    Word Γ (fun i => matrix (b i) ((l i).map (T i).unop)) := by
  let k := fun i => (l i).length
  have hx := (h.liftFin k).get (hl.liftFin k) Sigma.snd (Num.finIndex Γ k)
  exact Elimination.map_rows (p := p) (V := V) (cs := fun i => (axes (b i)).tests)
    (l := l) (fun i => (T i).unop) (Elimination.count hl)
    ((h.liftFin k).eval (fun z => T z.1) (ht.liftFin k) (fun z => (l z.1).get z.2) hx)

namespace Correction

variable (h : Correction Γ b a)
include h

theorem copies_input (l r : ∀ i, List (V i))
    (hl : Word Γ (fun i => matrix (b i) (l i)))
    (hr : Word Γ (fun i => matrix (b i) (r i))) :
    UnitRAM.Input Γ (fun i => copies (b i) (a i) (l i) (r i)) := by
  have hc := opposite h.visible
  refine ⟨hc,h.space.size,hl,hr,?_⟩
  intro β Δ e k he u v hu hv
  have w := h.weaken (Δ := Δ) (e := e) ⟨k,he⟩
  change ∀ i, (C (e i))ᵐᵒᵖ at u
  exact w.eval (fun i => (u i).unop)
    (hu.congr fun i => unop_vector (a (e i)) (u i)) v hv

theorem align {G : α → Type} [∀ i, Group (G i)]
    (D : ∀ i, GI.Position.Batches.Context (ZMod (p i)) (G i) (V i) (C i))
    (l r : ∀ i, List (V i)) (g : ∀ i, G i)
    (hl : Word Γ (fun i => matrix (b i) (l i)))
    (hr : Word Γ (fun i => matrix (b i) (r i)))
    (hg : Word Γ (fun i => vector (rowEndBasis (b i))
      (op ((D i).action.act (g i)).toLinearMap))) :
    Word Γ (fun i => unitCode (a i)
      ((D i).correction (Double.Base.prime (p i)) (a i) (b i) (l i) (r i) (g i))) := by
  have hT := h.space.map_rows l hl (fun i => op ((D i).action.act (g i)).toLinearMap) hg
  have w := UnitRAM.serves (h.copies_input (fun i => (D i).movedRows (l i) (g i)) r hT hr)
  exact w.congr fun i => copies_eq (b i) (a i) (D i) (l i) (r i) (g i)

end Correction

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
