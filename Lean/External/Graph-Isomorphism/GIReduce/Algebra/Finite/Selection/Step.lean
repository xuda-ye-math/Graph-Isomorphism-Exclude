module

public import GIReduce.Algebra.Finite.Selection.Quotient

@[expose] public section

/-!
# One step of solvable linear decomposition

A small centralizer contained in the scalar group finishes the search.
Otherwise, examine the last nontrivial derived layer of this centralizer
over the scalars. An enlarged center restarts the search. If the center
does not grow, the quadratic degree bound permits direct selection of
a chief section and either a scalar restart or layer growth.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame.Stage

open Module Solvable Subgroup
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P] {N : Frame p P}
    (X : N.Stage) (hn : 0 < N.dimension)

def onChief (s : List N.G) (hl : s.length ≤ Nat.card P * Nat.card P)
    [(listGroup s).Normal] (hc : listGroup s ≤ X.C)
    (h : ∀ _ : X.A.Normal, ChiefStep X.A (listGroup s)) : X.Move := by
  have hA : X.A.Normal := X.normalA
  by_cases he : N.commutingTest s
  · exact X.restart hn s hl inferInstance ((N.commutingTest_iff _).mp he) (h hA).strict
  · have ht : X.A ≤ N.central (listGroup s) :=
      X.layer.le.trans (commuteWith_flip hc)
    have M := X.layer_of_chief (h hA) ht (fun hh => he ((N.commutingTest_iff s).mpr hh))
    exact X.extend s hc M h

def onSmallLayer (d : List N.G) [(listGroup d).Normal] (ha : X.A < listGroup d)
    (hc : listGroup d ≤ X.C) (hi : X.A.relIndex (listGroup d) ≤ N.dimension^2) : X.Move := by
  have hA : (listGroup X.a).Normal := X.normalA
  let s := N.chiefRows X.a d
  have h := N.chief_spec X.a d hi ha
  have hN : (listGroup s).Normal := h.choose
  have hs : listGroup s ≤ listGroup d ∧ ChiefStep (listGroup X.a) (listGroup s) := h.choose_spec
  exact X.onChief hn s (N.chief_length X.a d hi ha) (hs.1.trans hc) (fun _ => hs.2)

def onDerived [IsDomain (N.algebra X.A)] (d : List N.G) [(listGroup d).Normal]
    (ha : X.A < listGroup d) (hc : listGroup d ≤ X.C) (hd : ⁅listGroup d,listGroup d⁆ ≤ X.A) :
    X.Move := by
  have := N.dimension_pos_iff.mp hn
  have := N.finite_algebra X.A
  have := N.algebra_commutes X.commutes
  have he : X.A ≤ N.central (listGroup d) :=
    X.layer.le.trans (commuteWith_flip hc)
  let z := N.centerList X.a d hd he
  have hz : listGroup z = listGroup d ⊓ N.central (listGroup d) := N.centerList_eq X.a d hd he
  by_cases ht : N.contains X.a z
  · have hL : Layer N.imageMap X.A (listGroup d) :=
      ⟨ha.le,he,by rw [← map_commutator]; exact Subgroup.map_mono hd,
        hz.ge.trans ((N.contains_iff X.a z).mp ht)⟩
    have hi : X.A.relIndex (listGroup d) ≤ N.dimension^2 := by
      rw [N.dimension_eq]
      exact hL.degree (N.image_mem X.A)
    exact X.onSmallLayer hn d ha hc hi
  · have := N.central_normal (listGroup d)
    have hN : (listGroup z).Normal := by rw [hz]; infer_instance
    have h₁ : X.A < listGroup z := lt_of_le_not_ge ((le_inf ha.le he).trans hz.ge)
      (fun hh => ht ((N.contains_iff X.a z).mpr hh))
    have h₂ : listGroup z ≤ N.central (listGroup z) :=
      (hz.le.trans inf_le_right).trans (commuteWith_le (hz.le.trans inf_le_left))
    exact X.restart hn z (N.centerList_length X.a d hd he) hN h₂ h₁

def onField [IsDomain (N.algebra X.A)] : X.Move := by
  have hA : (listGroup X.a).Normal := X.normalA
  have hE : X.E.Normal := X.normalE
  have hC : X.C.Normal := N.central_normal X.E
  have hi := X.central_bound hn
  let c := N.centralList X.e
  have he : listGroup c = X.C := N.centralList_eq _ hi
  by_cases ht : N.contains X.a c
  · have hle : X.C ≤ X.A := he.ge.trans ((N.contains_iff _ _).mp ht)
    exact .done (.commuting X.a ((index_antitone hle).trans hi) (N.restrict_abelian X.commutes))
  · have hn' : (listGroup c).Normal := he.symm ▸ hC
    have h : X.A < listGroup c := lt_of_le_not_ge (X.layer.central.trans he.ge)
      (fun h => ht ((N.contains_iff _ _).mpr h))
    have hd := N.layerRows_spec_of_le X.a c h X.residual
    have := hd.1
    exact X.onDerived hn (N.layerRows X.a c) hd.2.1 (hd.2.2.1.trans he.le) hd.2.2.2

def step : X.Move :=
  have := X.normalA
  N.inspectWith hn X.a X.commutes Move.done (fun _hd => X.onField hn)

end GI.FiniteAlgebra.Dispatch.Frame.Stage
