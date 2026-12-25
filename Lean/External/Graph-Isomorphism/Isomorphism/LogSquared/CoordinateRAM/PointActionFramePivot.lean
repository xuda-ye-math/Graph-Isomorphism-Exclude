module

public import GIReduce.LogSquared.Coordinates.FrameCorner
public import Isomorphism.LogSquared.CoordinateRAM.AxisSearch
public import Isomorphism.LogSquared.CoordinateRAM.TensorRead

@[expose] public section

/-! # An ordered pivot for a frame known only by its conjugation action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.FrameScale
open GI.RAM.First.Quartic.Inflation.Affine
namespace FramePlay
open scoped _root_.Classical
variable {p k n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V W : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (K i) (W i)]
    {d : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (c : ∀ i, Basis (Fin (m i)) (K i) (W i))
    (e : ∀ i, V i ≃ₗ[K i] W i)

def Conjugation (Γ : Formula.Context α) (d : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ j l : ∀ z, Fin (n (u z)), Num Δ (fun z => (j z).val) → Num Δ (fun z => (l z).val) →
    ∀ r s : ∀ z, Fin (m (u z)), Num Δ (fun z => (r z).val) → Num Δ (fun z => (s z).val) →
    TensorPlay.Scalar Δ (fun z => d (u z)) (fun z =>
      conjugated (b (u z)) (c (u z)) (e (u z)) (j z) (l z) (r z) (s z))

theorem pivot (h : Nonunit.Visible Γ d) (hm : Num Γ m)
    (t : Conjugation b c e Γ d) (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (corner (b i) (c i) (e i) (j i)).1.val) ∧
    Num Γ (fun i => (corner (b i) (c i) (e i) (j i)).2.val) := by
  let a := fun i => (first_corner (b i) (c i) (e i) (j i)).choose
  suffices ha : Num Γ (fun i => (a i).val) from TensorPlay.halves hm a ha
  have test : ∀ {β : Type} {Δ : Formula.Context β} (u : β → α), Inclusion Γ Δ u →
      ∀ v : ∀ z, Fin (m (u z) * m (u z)), Num Δ (fun z => (v z).val) →
      Num Δ (fun z => bit (cornerTest (b (u z)) (c (u z)) (e (u z)) (j (u z)) (v z) = true)) := by
    intro β Δ u inc v hv
    obtain ⟨hr,hs⟩ := TensorPlay.halves (hm.weaken inc) v hv
    exact TensorPlay.scalarTest (h.weaken inc) (t inc _ _ (hj.weaken inc) (hj.weaken inc) _ _ hr hs)
  obtain ⟨v,hv,w⟩ := CoverPlay.firstOfFn (f := fun i => (id : Fin (m i * m i) → _))
    (q := fun i => cornerTest (b i) (c i) (e i) (j i)) (g := a) (hm.mul hm)
    test (fun i => (first_corner (b i) (c i) (e i) (j i)).choose_spec)
  exact hv.congr fun i => congrArg Fin.val (w i)

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
