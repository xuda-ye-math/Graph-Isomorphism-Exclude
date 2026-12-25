module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Space
public import Isomorphism.SingleExponential.Auxiliary.Operators.Trials
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter

@[expose] public section

/-!
# Finding the escaping vector

Use a membership test against the supplied spanning list and compare
the native orbit dimension with the explicit bound. The existence
proof ensures that the filtered list has a first row.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input

open Formula First.Quartic.Inflation.Affine.Mixed

private theorem head {α : Type} {Γ : Formula.Context α} {X : α → Type}
    {f : ∀ i, X i → Bits} {t : ∀ i, List (X i)} (ht : Archive.Visible Γ f t)
    (hne : ∀ i, t i ≠ []) :
    Word Γ (fun i => f i ((t i).head (hne i))) := by
  let j := fun i => (⟨0,List.length_pos_of_ne_nil (hne i)⟩ : Fin (t i).length)
  exact (ht.get j (Num.const Γ 0)).congr fun _ => by rw [List.head_eq_getElem]; rfl

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM Equiv
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators.Escape

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {X G F A : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Group (G i)] [∀ i, Field (F i)] [∀ i, Ring (A i)]
    [∀ i, Algebra (ZMod (p i)) (F i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Algebra (F i) (A i)] [∀ i, IsScalarTower (ZMod (p i)) (F i) (A i)]
    {d : ∀ i, Tables.Subset.Domain (X i)} {π : ∀ i, G i →* Perm (X i)}
    {ρ : ∀ i, G i →* A i ≃ₐ[F i] A i} {l : ∀ i, List (G i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Input Γ d π ρ l b)
include h

variable {m : α → ℕ} (a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (F i))
    (ha : Word Γ (fun i => matrix (b i) (scalarRows (a i) (A i))))
include ha

variable (J : ∀ i, Subalgebra (F i) (A i))
    (x : ∀ i, List (A i))
    (eq : ∀ i, rowSpan (ZMod (p i)) (x i) = (J i).toSubmodule.restrictScalars (ZMod (p i)))
    (hx : Word Γ (fun i => matrix (b i) (x i)))
include eq hx

theorem threshold :
    Num Γ (fun i => bound (Fintype.card (X i)) (finrank (F i) (J i))) :=
  (ShortRAM.cap h.budget 8003).mul
    (Cap.fixed_power (h.nativeDimension a ha (fun i => (J i).toSubmodule) x eq hx) 3)

theorem good (z : ∀ i, A i) (hz : Word Γ (fun i => vector (b i) (z i))) :
    Num Γ (fun i => bit (Good (ρ i) (J i) (Fintype.card (X i)) (z i))) := by
  have hm := Elimination.member (fun i => axes (b i)) x z h.space.prime hx hz
  have hu := bit_isZero ((h.rank a ha z hz).sub (h.threshold a ha J x eq hx))
  apply (bit_and (bit_not hm) hu).congr
  intro i
  rw [Nat.sub_eq_zero_iff_le,eq]
  rfl

variable [∀ i, Finite (A i)] [∀ i, IsSemisimpleRing (A i)]
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
variable [∀ i, Fintype (Label (A i))]
open scoped Classical

theorem successful :
    Archive.Visible Γ (fun i => vector (b i))
      (fun i => passed (d i) (π i) (h.faithful i) (b i) (ρ i) (J i)) := by
  let t := fun i => trials (d i) (π i) (h.faithful i) (b i) (ρ i)
  let k := fun i => (t i).length
  have w := archive h.space h.trialRows
  have g := (h.liftFin k).good (fun z => a z.1) (ha.liftFin k)
    (fun z => J z.1) (fun z => x z.1) (fun z => eq z.1) (hx.liftFin k)
    (fun z => (t z.1).get z.2) w.entries
  exact Archive.Visible.filter w
    (fun i z => decide (Good (ρ i) (J i) (Fintype.card (X i)) z))
    (g.congr fun _ => by rw [decide_eq_true_eq])

theorem choose (hp : ∀ i, J i ≠ ⊤) :
    Word Γ (fun i => vector (b i)
      (selected (d i) (π i) (h.faithful i) (b i) (ρ i) (J i) (hp i))) :=
  head (h.successful a ha J x eq hx)
    (fun i => nonempty (d i) (π i) (h.faithful i) (b i) (ρ i) (J i) (hp i))

end GI.RAM.Auxiliary.SingleExponential.EscapeRAM.Input
