module

public import Isomorphism.LogSquared.AlphabetRAM.Bijection

@[expose] public section

/-! # Transporting a natural-letter choice through a fixed multiplication table -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


namespace Fixed


variable {T U X Y : Type} [Group T] [Group U] [Group X] [Group Y] {r j : ℕ}

abbrev Law (r : ℕ) := Fin r → Fin r → Fin r
abbrev Alt (j : ℕ) := alternatingGroup (Fin j)

def law (e : Fin r ≃ T) : Law r := fun x y => e.symm (e x * e y)

def Recognized (L : Law r) (j : ℕ) :=
  ∃ v : Fin r ≃ Alt j, ∀ x y, v (L x y) = v x * v y

def identify (e : Fin r ≃ T) (h : Recognized (law e) j) : T ≃* Alt j where
  toEquiv := e.symm.trans h.choose
  map_mul' x y := by
    change h.choose (e.symm (x * y)) = h.choose (e.symm x) * h.choose (e.symm y)
    have a := h.choose_spec (e.symm x) (e.symm y)
    simpa only [law,Equiv.apply_symm_apply] using a

theorem recognize (e : Fin r ≃ T) :
    Recognized (law e) j ↔ Nonempty (T ≃* Alt j) := by
  refine ⟨fun h => ⟨identify e h⟩,?_⟩
  rintro ⟨a⟩
  exact ⟨e.trans a.toEquiv,fun x y => by simp [law]⟩

def naturalModel (e : Fin r ≃ T) (hj : 7 ≤ j) (h : Recognized (law e) j) :
    NaturalModel T := ⟨j,hj,identify e h⟩

def row (e : Fin r ≃ T) (f : Fin r ≃ U) (g : T ≃* U) :=
  fun i => f.symm (g (e i))

theorem transport_eq (e : Fin r ≃ T) (f : Fin r ≃ U) (g : T ≃* U)
    (hj : 7 ≤ j) (h : Recognized (law e) j) (k : Recognized (law f) j) (x : Alt j) :
    (naturalModel e hj h).onGroups (naturalModel f hj k) g x =
      k.choose (row e f g (h.choose.symm x)) := rfl

theorem consistent (e : Fin r ≃ T) (f : Fin r ≃ U) (g : T ≃* U)
    (e' : Fin r ≃ X) (f' : Fin r ≃ Y) (g' : X ≃* Y)
    (hj : 7 ≤ j) (h : Recognized (law e) j) (k : Recognized (law f) j)
    (h' : Recognized (law e') j) (k' : Recognized (law f') j)
    (he : law e = law e') (hf : law f = law f') (hg : row e f g = row e' f' g') :
    ((naturalModel e hj h).induced (naturalModel f hj k) g : Fin j ≃ Fin j) =
      (naturalModel e' hj h').induced (naturalModel f' hj k') g' := by
  apply GI.Alternating.relabel_unique (by rw [Nat.card_fin]; change 4 ≤ j; omega)
  refine ((naturalModel e hj h).induced_eq (naturalModel f hj k) g).trans
    (Eq.trans ?_ ((naturalModel e' hj h').induced_eq (naturalModel f' hj k') g').symm)
  apply MulEquiv.ext
  intro x
  change k.choose (row e f g (h.choose.symm x)) = k'.choose (row e' f' g' (h'.choose.symm x))
  rw [hg]
  have cohere : ∀ {a b : Law r} (h₁ : Recognized a j) (h₂ : Recognized b j),
      a = b → h₁.choose = h₂.choose := by
    rintro _ _ _ _ rfl
    rfl
  rw [cohere h h' he,cohere k k' hf]

end Fixed

end GI.LogSquared.Alphabet
end
