module

public import Equivalence.Ree.Rows

@[expose] public section

/-!
# Coordinates on the faithful short module

The labels below are either Cartan nodes or indices into AxiomMath's
certified enumeration of the roots. Injectivity and cardinality certify
that the coordinates exhaust the restriction of the adjoint module.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag

variable {t : ReeTag} {τ : Tag} {K : Type} [Field K] {J : Type}

abbrev Address (τ : Tag) := Fin τ.rank ⊕ ℕ

def validAt (t : ReeTag) : Address t.tag → Prop
  | .inl i => i ∉ t.longSet
  | .inr k => k < t.tag.rootCertificate.roots.length ∧
      t.quadForm (t.tag.rootCertificate.root k) = 2

def atRoot (v : RootModule τ K) (k : ℕ) : K := rootAt v (τ.rootCertificate.root k)

def entry (v : RootModule τ K) : Address τ → K
  | .inl i => cartanAt v i
  | .inr k => atRoot v k

def label : (a : Address t.tag) → validAt t a → ↥t.shortLabels
  | .inl i, h => ⟨.inl i, h⟩
  | .inr k, h =>
    ⟨.inr ⟨t.tag.rootCertificate.root k, RootWalk.isRoot_rootCertificate_root h.1⟩,
      by
        change t.lengthParam (t.tag.rootCertificate.root k) = 1
        rw [lengthParam, h.2]
        norm_num⟩

theorem label_inj {a b : Address t.tag} (ha : validAt t a) (hb : validAt t b)
    (he : label a ha = label b hb) : a = b := by
  have he' := congrArg Subtype.val he
  cases a <;> cases b <;> simp only [label, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he' ⊢
  · exact he'
  · exact RootWalk.rootCertificate_root_injOn ha.1 hb.1 (congrArg Subtype.val he')

structure Frame (t : ReeTag) (J : Type) where
  index : J → Address t.tag
  valid : ∀ j, validAt t (index j)
  inj : Function.Injective index
  card : Nat.card J = t.shortDim

namespace Frame

variable (f : Frame t J)

def labels : J ≃ ↥t.shortLabels :=
  Equiv.ofBijective (fun j => label (f.index j) (f.valid j))
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨fun j k h => f.inj (label_inj (f.valid j) (f.valid k) h),
        f.card.trans t.card_shortLabels.symm⟩)

def read (K : Type) [Field K] : t.shortModule K ≃ₗ[K] (J → K) :=
  (LinearEquiv.ofEq _ _ (t.shortModule_eq_supported K)).trans
    ((Finsupp.supportedEquivFinsupp t.shortLabels).trans
      ((Finsupp.linearEquivFunOnFinite K K _).trans (LinearEquiv.funCongrLeft K K f.labels)))

theorem read_apply (v : t.shortModule K) (j : J) :
    f.read K v j = entry v.val (f.index j) := by
  change v.val (label (f.index j) (f.valid j)).val = _
  generalize f.valid j = h
  revert h
  cases f.index j with
  | inl i => exact fun _ => rfl
  | inr k =>
    intro h
    rw [entry, atRoot, rootAt, dite_eq_left (RootWalk.isRoot_rootCertificate_root h.1)]
    rfl

variable [CharP K t.prime]

def rep (f : Frame t J) (K : Type) [Field K] [CharP K t.prime] :
    adjointGroup t.tag K →* ((J → K) ≃ₗ[K] J → K) :=
  (f.read K).autCongr.toMonoidHom.comp (t.shortRep K (CharP.cast_eq_zero K t.prime))

theorem faithful [Finite K] : Function.Injective (f.rep K) :=
  (f.read K).autCongr.injective.comp (shortRep_injective (t := t) (K := K))

theorem apply_read (g : adjointGroup t.tag K) (v : t.shortModule K) :
    f.rep K g (f.read K v) = f.read K (t.shortRep K (CharP.cast_eq_zero K t.prime) g v) := by
  simp only [rep, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    LinearEquiv.autCongr_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem apply_entry (g : adjointGroup t.tag K) (v : t.shortModule K) (j : J) :
    f.rep K g (f.read K v) j = entry (g.val.val v.val) (f.index j) := by
  rw [apply_read, read_apply, coe_shortRep_apply]

end Frame

theorem long_zero (v : t.shortModule K) (k : ℕ)
    (h : t.quadForm (t.tag.rootCertificate.root k) ≠ 2) : atRoot v.val k = 0 := by
  have hv := v.property
  simp only [shortModule_eq_supported, Finsupp.mem_supported'] at hv
  rw [atRoot, rootAt]
  split
  · apply hv
    change ¬ t.lengthParam (t.tag.rootCertificate.root k) = 1
    rw [lengthParam, div_eq_iff (by norm_num : (2 : ℚ) ≠ 0), one_mul]
    exact fun he => h (by exact_mod_cast he)
  · rfl

theorem long_node_zero (v : t.shortModule K) (i : Fin t.tag.rank) (h : i ∈ t.longSet) :
    cartanAt v.val i = 0 := by
  have hv := v.property
  simp only [shortModule_eq_supported, Finsupp.mem_supported'] at hv
  exact hv (.inl i) fun hn => hn h

end GI.Equivalence.Ree
