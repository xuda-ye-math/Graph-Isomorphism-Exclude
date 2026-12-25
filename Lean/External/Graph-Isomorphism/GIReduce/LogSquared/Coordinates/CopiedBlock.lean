module

public import GIReduce.LogSquared.Coordinates.RefinedChoice
public import GIReduce.LogSquared.Coordinates.OrbitMatch

@[expose] public section

/-! # Recover the indexed line at the orbit representative and pull its projector back -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
namespace Physical
variable {E V W : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W]

def pullBlock (e : W ≃ₗ[E] V) (T : End E V) : End E W :=
  (e.symm.toLinearMap.comp T).comp e.toLinearMap

theorem pull_preserves (e : W ≃ₗ[E] V) {f : Dual E V} {T : End E V}
    (ht : PreservesQuotient f T) :
    PreservesQuotient (f.comp e.toLinearMap) (pullBlock e T) :=
  ht.along e.toLinearMap e.injective _ (fun _ => e.apply_symm_apply _)

variable [DecidableEq E] (u : W ≃ₗ[E] V)
    {A : Option (LineTable E W)} (ne : Nonempty (choice A).I)
    (m : Fin (lineDigit A ne).count)

theorem copiedDigit (L : LineTable E V) (ha : A = some (L.along u)) :
    ∃ j : L.Index, j.val = m.val ∧ ∀ T : End E V, PreservesQuotient (L.read j) T →
      preservesOne (choice A) ((lineDigit A ne).key m) (pullBlock u T) := by
  subst A
  change (L.along u).Index at m
  let j := m.cast (L.along_length u)
  refine ⟨j,rfl,?_⟩
  intro T ht
  change PreservesQuotient ((L.along u).read m) _
  have eq : (L.along u).read m = (L.read j).comp u.toLinearMap := by
    exact List.getElem_map (f := u.dualMap) (l := L.forms) (i := m.val) (h := m.isLt)
  rw [eq]
  exact pull_preserves u ht

variable [FiniteDimensional E V] {J : Type} [Group J] {Q : ProjectiveRight E J V}
    {t : List (Fourth E (Dual E V))} (ht : FourthLines Q t)
    {w : List (Fourth E V)} (hw : Spans E w)
    {D : Option (LineTable E (Fourth E W))} (nd : Nonempty (choice D).I)
    (r : Fin (lineDigit D nd).count)

theorem pairedDigit (hd : D = some (LineTable.copy u ht hw)) :
    ∃ j : Fin t.length, j.val = r.val ∧ pairing E V (t.get j) ≠ 0 ∧
      ∀ T : End E (Fourth E V), PreservesQuotient (pairing E V (t.get j)) T →
        preservesOne (choice D) ((lineDigit D nd).key r) (pullBlock (fourth E u) T) := by
  let L := LineTable.refined ht hw
  obtain ⟨k,hk,h⟩ := copiedDigit (fourth E u) nd r L hd
  let j := k.cast (show L.forms.length = t.length from List.length_map _)
  have eq : L.read k = pairing E V (t.get j) :=
    List.getElem_map (f := pairing E V) (l := t) (i := k.val) (h := k.isLt)
  refine ⟨j,hk,eq ▸ L.ne k,?_⟩
  rw [← eq]
  exact h

end Physical

end GI.LogSquared.Coordinates.Native
end
