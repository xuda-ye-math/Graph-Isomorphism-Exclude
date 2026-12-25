module

public import Equivalence.Ree.Frame

@[expose] public section

/-!
# Weyl representatives and the pins in the two rank-two systems

Use the reduced words and the pinning tables of the upstream construction.
All group elements below are bundled in the adjoint group, the domain of
the faithful short representation.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag

open _root_.CFSG.LieType.Simplicity

variable {τ : Tag} {K : Type} [Field K]

def liftW (τ : Tag) (i : Fin τ.rank) (u : Kˣ) : adjointGroup τ K :=
  xElement i u.val * yElement i (-u⁻¹.val) * xElement i u.val

theorem liftW_val (i : Fin τ.rank) (u : Kˣ) : (liftW τ i u).val = weylElt τ K i u :=
  (weylElt_eq_xUnit_mul i u).symm

theorem liftW_one (i : Fin τ.rank) :
    weylElement τ K i = xElement i 1 * yElement i (-1) * xElement i 1 := by
  have h : weylElement τ K i = liftW τ i (1 : Kˣ) :=
    Subtype.ext (liftW_val i (1 : Kˣ)).symm
  rw [h, liftW, inv_one]
  rfl

theorem liftW_inv (i : Fin τ.rank) :
    (weylElement τ K i)⁻¹ = xElement i (-1) * yElement i 1 * xElement i (-1) := by
  have h : (weylElement τ K i)⁻¹ = liftW τ i (-1 : Kˣ) :=
    Subtype.ext ((weylElt_inv i (1 : Kˣ)).trans (liftW_val i (-1 : Kˣ)).symm)
  rw [h, liftW, inv_neg, inv_one, Units.val_neg, neg_neg]
  rfl

theorem torus_word (i : Fin τ.rank) (u : Kˣ) :
    torusElement τ K i u = liftW τ i u * (weylElement τ K i)⁻¹ := by
  apply Subtype.ext
  change torusElt τ K i u = (liftW τ i u).val * (weylElt τ K i 1)⁻¹
  rw [liftW_val, weylElt_inv, torusElt]

def orbitLift (t : ReeTag) (K : Type) [Field K] (j : Fin t.fixedOrbitCount) :
    adjointGroup t.tag K :=
  ((t.fixedOrbitWord j).map (weylElement _ K)).prod

theorem orbitLift_val (t : ReeTag) (j : Fin t.fixedOrbitCount) :
    (orbitLift t K j).val = canonicalRep (coxeterSystem t.tag) K (t.fixedOrbitElement j) := by
  have hr : (coxeterSystem t.tag).IsReduced (t.fixedOrbitWord j) := by
    cases t with
    | G2 => exact isReduced_reeOrbitWord .G2 (0 : Fin 2)
    | F4 =>
      change Fin 2 at j
      fin_cases j
      · exact isReduced_reeOrbitWord .F4 (0 : Fin 4)
      · exact isReduced_reeOrbitWord .F4 (1 : Fin 4)
  rw [fixedOrbitElement, canonicalRep_wordProd hr, orbitLift]
  change (adjointGroup t.tag K).subtype ((t.fixedOrbitWord j).map (weylElement _ K)).prod = _
  rw [map_list_prod, List.map_map]
  rfl

/-- The two nonsimple pins in F₄ and the four in G₂ are obtained by
a simple reflection or by a two-letter Weyl word. -/
theorem pin_word (α : Fin τ.rank → ℤ) (i : Fin τ.rank) (w : List ℕ)
    (h : pinnedData τ α = (i, w, 1)) (a : K) :
    pinnedX τ K α a =
      (w.map (fun j => weylElt τ K (τ.idx j) 1)).reverse.prod *
      xUnit τ K i a * (w.map (fun j => weylElt τ K (τ.idx j) 1)).reverse.prod⁻¹ := by
  simp only [pinnedX, pinnedWeyl, h, one_smul]

theorem pin_test {α : Fin τ.rank → ℤ} {i : Fin τ.rank} {w : List ℕ}
    (hp : ∀ j, ∃ k, α k ≠ (Pi.single j 1 : Fin τ.rank → ℤ) k)
    (hn : ∀ j, ∃ k, α k ≠ -(Pi.single j 1 : Fin τ.rank → ℤ) k)
    (ht : let k := τ.witnesses.roots.findIdx fun c => decide (decodeVec c = α)
          (τ.idx (τ.witnesses.seeds.getD k 0), decodeWord (τ.witnesses.words.getD k 0),
            (1 : ℤ)) = (i, w, 1)) :
    pinnedData τ α = (i, w, 1) := by
  have np : ¬ ∃ j, α = Pi.single j 1 := by
    rintro ⟨j, he⟩
    obtain ⟨k, hk⟩ := hp j
    exact hk (congrFun he k)
  have nn : ¬ ∃ j, α = -Pi.single j 1 := by
    rintro ⟨j, he⟩
    obtain ⟨k, hk⟩ := hn j
    exact hk (congrFun he k)
  rw [pinnedData, dite_eq_right np, dite_eq_right nn]
  exact ht

end GI.Equivalence.Ree
