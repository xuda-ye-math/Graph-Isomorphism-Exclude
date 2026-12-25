module

public import GITheory.Auxiliary.Radical.Residues
public import GITheory.Auxiliary.Radical.Affine

@[expose] public section

/-!
# Current subgroup of lifts during compression of a single layer

The kernel consists of all internal motions whose residues belong to
the current coefficient algebra. The initial group contains all lifts.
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

structure Current where
  coeff : Subalgebra F (W M)
  le : coeff ≤ L.base
  valid : G → L.motions → Prop
  original : ∀ {a g}, valid a g → S.valid a g
  mul : ∀ {a b g h}, valid a g → valid b h → valid (a*b) (g*h)
  inv : ∀ {a g}, valid a g → valid a⁻¹ g⁻¹
  kernel : ∀ g, valid 1 g ↔ L.internal g ∧ (L.image g).val ∈ coeff
  normal : ∀ {a g}, valid a g → Normalizes coeff (L.image g)
  choose : G → L.motions
  full : ∀ a, valid a (choose a)

def initial : S.Current where
  coeff := L.base
  le := le_rfl
  valid := S.valid
  original h := h
  mul := S.mul
  inv := S.inv
  kernel g := by rw [S.kernel]; exact ⟨fun h => ⟨h,L.member h⟩,And.left⟩
  normal _ := L.normalize _
  choose := S.choose
  full := S.full

namespace Current

variable {S} (K : S.Current)
  {a : G} {g h : L.motions}

theorem one : K.valid 1 1 := (K.kernel _).mpr
  ⟨⟨L.first.one_mem,L.second.one_mem⟩,by rw [map_one,Units.val_one]; exact K.coeff.one_mem⟩

theorem difference (hg : K.valid a g) (hh : K.valid a h) : K.valid 1 (g*h⁻¹) := by
  simpa only [mul_inv_cancel] using K.mul hg (K.inv hh)

def family : Family F G (W M) where
  coeff := K.coeff
  lift i := L.image (K.choose i)
  normal _ := K.normal (K.full _)
  one := ((K.kernel _).mp (K.full 1)).2
  factor i j := by
    have h := K.difference (K.mul (K.full i) (K.full j)) (K.full (i*j))
    simpa only [map_mul,map_inv] using ((K.kernel _).mp h).2

theorem permits (h : K.valid a g) : K.family.allows a (L.image g) := by
  have ht := ((K.kernel _).mp (K.difference h (K.full a))).2
  rw [map_mul,map_inv] at ht
  exact ht

theorem realizes [Finite M] {p : (W M)ˣ} (h : K.family.allows a p) :
    ∃ g, K.valid a g ∧ L.image g = p := by
  obtain ⟨c,hc,rfl⟩ := (K.family.iff_unit _ _).mp h
  obtain ⟨v,hv,he⟩ := L.liftable c (K.le hc)
  have ht : K.valid 1 v := (K.kernel v).mpr ⟨hv,he.symm ▸ hc⟩
  refine ⟨v*K.choose a,by simpa only [one_mul] using K.mul ht (K.full a),?_⟩
  rw [map_mul,he]
  rfl

def complete (w y : L.V) := ∀ a g, S.valid a g → S.hits w a g y → K.valid a g

def keeps (w : L.V) := K.complete w (-w)

def answer (w y : L.V) (a : G) := ∃ g, K.valid a g ∧ S.hits w a g y

theorem answer_iff [Finite M] {w : L.V} (hw : L.linear w = L.delta) {t : L.Target}
    (h : K.complete w (t.moved w)) (a : G) : K.answer w (t.moved w) a ↔ S.exact t a := by
  rw [S.exact_iff w t a hw]
  exact ⟨fun ⟨g,hg,he⟩ => ⟨g,K.original hg,he⟩,fun ⟨g,hg,he⟩ => ⟨g,h _ _ hg he,he⟩⟩

end Current

end Lifts

end Layer

end GI.Auxiliary.Radical
