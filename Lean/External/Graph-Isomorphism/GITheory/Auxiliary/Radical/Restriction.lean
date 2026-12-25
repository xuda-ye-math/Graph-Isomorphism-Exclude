module

public import GITheory.Auxiliary.Radical.Current
public import GITheory.Auxiliary.Radical.Separation

@[expose] public section

/-!
# The two actions on the current coefficient algebra

Even after compression, conjugation by a lift acts on the two
coefficients through the same residue. The right regular module
provides a faithful test space.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G : Type*} [Group G]
variable {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G)

namespace Current

variable {S} (K : S.Current)

variable (s : L.Section) {a : G} {g h : L.motions}

def embed : K.coeff →ₐ[F] L.base := Subalgebra.inclusion K.le

def actions : Actions F K.coeff K.coeff L.V := s.actions.restrict K.embed K.embed

def rep : (↥K.coeff)ᵐᵒᵖ →ₐ[F] End F (W M) :=
  (show (W M)ᵐᵒᵖ →ₐ[F] End F (W M) from Algebra.lsmul F F (W M)).comp K.coeff.val.op

theorem rep_op (c : K.coeff) (x : W M) : K.rep (op c) x = x*c.val := rfl

theorem faithful : Function.Injective K.rep := by
  intro c d he
  have hh : (1 : W M) * c.unop.val = 1 * d.unop.val := LinearMap.congr_fun he 1
  rw [one_mul,one_mul] at hh
  exact unop_injective (Subtype.ext hh)

def forms := (K.actions s).forms K.rep K.rep

theorem left (c : K.coeff) {r : L.matched} (hr : L.read r = K.embed c) :
    (K.actions s).left c = L.onLeft r := by
  change s.actions.left (K.embed c) = _
  rw [← hr,s.left_read]

theorem post (c : K.coeff) {r : L.matched} (hr : L.read r = K.embed c) :
    (K.actions s).post c = L.onRight r := by
  change s.actions.post (K.embed c) = _
  rw [← hr,s.post_read]

theorem read_conjugate (hg : K.valid a g) (c : K.coeff)
    {r : L.matched} (hr : L.read r = K.embed c) :
    L.read (L.conjugate g r) = K.embed ((K.normal hg).inverse.change c) := by
  apply Subtype.ext
  change L.proj _ = ((L.image g)⁻¹).val * c.val * (L.image g).val
  have hp : L.proj r = c.val := congrArg Subtype.val hr
  rw [L.read_image,hp]

theorem act_left (hg : K.valid a g) (c : K.coeff) (x : L.V) :
    L.act g ((K.actions s).left c x) =
      (K.actions s).left ((K.normal hg).inverse.change c) (L.act g x) := by
  obtain ⟨r,hr⟩ := L.onto (K.embed c)
  rw [K.left s c hr,L.act_left,K.left s _ (K.read_conjugate hg c hr)]

theorem act_post (hg : K.valid a g) (c : K.coeff) (x : L.V) :
    L.act g ((K.actions s).post c x) =
      (K.actions s).post ((K.normal hg).inverse.change c) (L.act g x) := by
  obtain ⟨r,hr⟩ := L.onto (K.embed c)
  rw [K.post s c hr,L.act_right,K.post s _ (K.read_conjugate hg c hr)]

theorem kernel_clear (hg : K.valid 1 g) (x : L.V) :
    let c : K.coeff := ⟨(L.image g).val,((K.kernel _).mp hg).2⟩
    (K.actions s).left c (L.act g x) = (K.actions s).post c x := by
  intro c
  have he : L.read (L.coeff g ((K.kernel _).mp hg).1) = K.embed c := rfl
  rw [K.left s c he,K.post s c he,L.clear]

end Current

end Lifts

end Layer

end GI.Auxiliary.Radical
