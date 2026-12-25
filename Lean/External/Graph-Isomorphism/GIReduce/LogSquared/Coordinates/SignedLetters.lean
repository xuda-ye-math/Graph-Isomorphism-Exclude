module

public import GIReduce.LogSquared.Coordinates.BinaryChart
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Presentation

@[expose] public section

/-!
# A faithful binary chart on the union of the four supports and a sign pair
-/

namespace GI.LogSquared.Coordinates


namespace SignedLetters
open GI.LogSquared.Models GI.Vector.Source.Atoms Equiv

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] (B : Fin 4 → Finset Ω)
    (J : Subgroup (Perm Ω))

abbrev Points := (Σ c, Atom B c) ⊕ ℤˣ

theorem count : Nat.card (Points B) = (letters B).card + 2 := by
  rw [Points,Nat.card_sum,Nat.card_congr (unionEquiv B),Nat.card_eq_fintype_card,
    Fintype.card_coe,Nat.card_eq_fintype_card,Fintype.card_units_int]

def display : formal B J →* Perm (Points B) :=
  ((Perm.sumCongrHom _ _).comp
    ((Perm.sigmaCongrRightHom (Atom B)).prodMap (MulAction.toPermHom ℤˣ ℤˣ))).comp
      (formal B J).subtype

theorem faithful : Function.Injective (display B J) := by
  intro g h he
  apply Subtype.ext
  apply Prod.ext
  · funext c
    apply Perm.ext
    intro x
    have ha : (Sigma.mk c (g.val.1 c x) : Σ c, Atom B c) = Sigma.mk c (h.val.1 c x) :=
      Sum.inl.inj (DFunLike.congr_fun he (.inl ⟨c,x⟩))
    exact eq_of_heq (Sigma.mk.inj ha).2
  · have ha : g.val.2 * 1 = h.val.2 * 1 :=
      Sum.inr.inj (DFunLike.congr_fun he (.inr 1))
    rwa [mul_one,mul_one] at ha

variable (s : List (Perm Ω)) (hs : listGroup s = J)

noncomputable def chart : LinearChart (formal B J) ((letters B).card + 2) :=
  LinearChart.binary
    ⟨localList B J s hs,localList_full B J s hs,localList_nodup B J s hs⟩
    (display B J) (faithful B J) (count B)

end SignedLetters
end GI.LogSquared.Coordinates

