module

public import GITheory.Auxiliary.SingleExponential.Coloring.Links

@[expose] public section

/-!
# Correcting all even projections

Every target tuple whose entries are even and whose ordered pairs are
matched by the group is realized by a single derived group element.
The factor types may differ and no presentation of their diagonals is
part of the input.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv

variable {G I : Type*} [Group G] [Finite I]
  {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

theorem correct_even (a : ∀ i, G →* Perm (B i))
    (hs : ∀ i, 7 ≤ Nat.card (B i)) (ha : ∀ i, alternatingGroup (B i) ≤ (a i).range)
    (g : ∀ i, Perm (B i)) (hg : ∀ i, Perm.sign (g i) = 1)
    (hp : ∀ i j x y, ∃ k, a i k x = g i x ∧ a j k y = g j y) :
    ∃ k, ∀ i, a i k = g i := by
  have he (i : I) := derived_image (a i) (le_trans (by decide : 5 ≤ 7) (hs i)) (ha i)
  let p := fun i => onDerived (a i) (he i)
  let z : ∀ i, alternatingGroup (B i) :=
    fun i => ⟨g i,Perm.mem_alternatingGroup.mpr (hg i)⟩
  have hdiag : Simple.OnDiagonals p Set.univ z := by
    intro i _ j _ e h
    have hi := hs i
    have hj := hs j
    have heq := Alternating.same_degree (by omega) (by omega) e
    obtain ⟨f,rfl,_⟩ := Alternating.natural hi heq e
    have hlink := extend_link (a i) (a j) (by omega) f h
    apply Subtype.ext
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    rw [altCongrHom_apply_coe,permCongr_apply,symm_apply_apply]
    change f (g i x) = g j (f x)
    obtain ⟨k,hx,hy⟩ := hp i j x (f x)
    rw [← hx,← hy,hlink]
  obtain ⟨k,hk⟩ := (Simple.diagonal_iff p _ (Set.toFinite _)
    (fun i _ => alternatingGroup.isSimpleGroup ((show 5 ≤ 7 by decide).trans (hs i)))
    (fun i _ => Alternating.perfect ((show 5 ≤ 7 by decide).trans (hs i)))
    (fun i _ => onDerived_onto _ _) z).mpr hdiag
  exact ⟨k.val,fun i => congrArg Subtype.val (hk i (Set.mem_univ _))⟩

end GI.Auxiliary.SingleExponential.Coloring
