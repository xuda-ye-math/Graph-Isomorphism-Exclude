module

public import GIReduce.LogSquared.Coordinates.Unselected

@[expose] public section

/-! # Read a copied line action using the indices at its representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

namespace Physical
variable {E V W Z : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [AddCommGroup Z] [Module E Z]

def related (A : LineTable E V) (B : LineTable E W) (e : V ≃ₗ[E] W) (m n : ℕ) :=
  ∃ i : A.Index, ∃ j : B.Index, i.val = m ∧ j.val = n ∧ A.Sends B e i j

variable (A : LineTable E V) (u : W ≃ₗ[E] V) (v : Z ≃ₗ[E] V)

private theorem indexed (i : (A.along u).Index) (x : W) :
    (A.along u).read i x = A.read (i.cast (A.along_length u)) (u x) := by
  change ((A.forms.map u.dualMap)[i.val]'i.isLt) x = _
  exact congrArg (fun f : Module.Dual E W => f x)
    (List.getElem_map (f := u.dualMap) (l := A.forms) (i := i.val) (h := i.isLt))

theorem related_along [DecidableEq E] (e : W ≃ₗ[E] Z) (d : V ≃ₗ[E] V)
    (h : A.Compatible A d) (c : E) (hc : ∀ x, v (e x) = c • d (u x)) (m n : ℕ) :
    related (A.along u) (A.along v) e m n ↔ related A A d m n := by
  have key (i : (A.along u).Index) (j : (A.along v).Index)
      (hs : A.Sends A d (i.cast (A.along_length u)) (j.cast (A.along_length v))) :
      (A.along u).Sends (A.along v) e i j := by
    intro x hx
    rw [indexed] at hx
    rw [indexed,hc,map_smul,hs _ hx,smul_zero]
  constructor
  · rintro ⟨i,j,rfl,rfl,hs⟩
    obtain ⟨k,hk⟩ := h (i.cast (A.along_length u))
    let t := k.cast (A.along_length v).symm
    have ht : t.cast (A.along_length v) = k := Fin.ext rfl
    have he := hs.unique (key i t (ht.symm ▸ hk))
    exact ⟨_,k,rfl,(congrArg Fin.val he).symm,hk⟩
  · rintro ⟨i,j,rfl,rfl,hs⟩
    refine ⟨i.cast (A.along_length u).symm,j.cast (A.along_length v).symm,rfl,rfl,key _ _ ?_⟩
    simpa using hs

end Physical

end GI.LogSquared.Coordinates.Native
end
