module

public import GITheory.Group.Height.Alignment.Supports
public import GITheory.Group.Simple.Alternating.Support

@[expose] public section

/-!
# Recovering the maximal support by three-cycle membership

The complement of the existing two-majority test supports an alternating
group. It contains every support above the first threshold. The residual
image is normal in the coordinate of the entire inner intersection, so
simplicity forces its support to be this maximal set.
-/

namespace GI.Height.Alignment

open GI.Alternating Simple.Support Subgroup

variable {t : ℕ}

theorem onLetters_mono {u v : Finset (Fin t)} (h : u ⊆ v) : onLetters u ≤ onLetters v :=
  fun _ hx => mem_onLetters.mpr (Finset.Subset.trans (mem_onLetters.mp hx) h)

variable (U : Subgroup (alternatingGroup (Fin t))) [DecidablePred (· ∈ U)]

def selected : Finset (Fin t) := (active U)ᶜ

theorem selected_group : onLetters (selected U) ≤ U := inactive_group U

theorem selected_contains (ht : 16 ≤ t) (v : Finset (Fin t)) (hv : 2^10*t < 2^10*v.card + t)
    (h : onLetters v ≤ U) : v ⊆ selected U := by
  intro x hx
  apply Finset.mem_compl.mpr
  exact large_inactive U (by omega : 5 ≤ v.card) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (fun _ hs _ => (onLetters_mono hs).trans h) hx

theorem selected_equivariant (V : Subgroup (alternatingGroup (Fin t))) [DecidablePred (· ∈ V)]
    (f : Equiv.Perm (Fin t)) (he : U.map (MulAut.conjNormal f).toMonoidHom = V) :
    (selected U).map f.toEmbedding = selected V := by
  unfold selected
  rw [← equivariant U V f he]
  ext x
  rw [Finset.mem_map_equiv,Finset.mem_compl,Finset.mem_compl,Finset.mem_map_equiv]

theorem selected_eq {u : Finset (Fin t)} (ht : 16 ≤ t) (hu : 2^10*t < 2^10*u.card + t)
    (h : onLetters u ≤ U)
    (hn : ∀ a ∈ U, ∀ x ∈ onLetters u, a*x*a⁻¹ ∈ onLetters u) : u = selected U := by
  let v := selected U
  let Y := onLetters v
  let K := onLetters u
  have hs : u ⊆ v := selected_contains U ht u hu h
  have hl : K ≤ Y := onLetters_mono hs
  have hk : (K.subgroupOf Y).Normal := by
    constructor
    exact fun x hx a => hn _ (selected_group U a.property) x.val hx
  have h5 : 5 ≤ u.card := by omega
  have h5' := h5.trans (Finset.card_le_card hs)
  have hsimp {w : Finset (Fin t)} (hw : 5 ≤ w.card) : IsSimpleGroup (onLetters w) := by
    have := alternatingGroup.isSimpleGroup (show 5 ≤ Nat.card (Fin w.card) by rwa [Nat.card_fin])
    exact (onLettersEquiv w rfl).isSimpleGroup
  have : IsSimpleGroup Y := hsimp h5'
  have : IsSimpleGroup K := hsimp h5
  have hne : K.subgroupOf Y ≠ ⊥ :=
    (K.subgroupOf Y).nontrivial_iff_ne_bot.mp (subgroupOfEquivOfLe hl).surjective.nontrivial
  have he : K = Y := le_antisymm hl (subgroupOf_eq_top.mp (hk.eq_bot_or_eq_top.resolve_left hne))
  have hu' := letters_eq h5 (onLettersEquiv u rfl)
  have hv' := letters_eq h5' (onLettersEquiv v rfl)
  exact Finset.eq_of_subset_of_card_le hs
    (hu'.symm.trans ((letters_congr (MulEquiv.subgroupCongr he)).trans hv')).ge

variable {P T I : Type} [Group P] [Group T] {F A : Subgroup P}
    {s : ℕ} {p : I → F →* T} {W : Subgroup A} [W.Normal]
    {e : T ≃* alternatingGroup (Fin t)} {hw : W ≤ F.comap A.subtype}
    {u : I → Finset (Fin t)}

def innerProjection (A : Subgroup P) (p : I → F →* T)
    (e : T ≃* alternatingGroup (Fin t)) (i : I) : Subgroup (alternatingGroup (Fin t)) :=
  (e.toMonoidHom.comp (Proper.coord A (p i))).range

namespace Supports

variable (b : Supports p e hw s u)

include b

omit [W.Normal] in
theorem contained (i : I) : onLetters (u i) ≤ innerProjection A p e i := by
  rw [← b.image]
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  exact ⟨⟨w.val,hw w.property⟩,rfl⟩

theorem invariant (i : I) (a : alternatingGroup (Fin t)) (ha : a ∈ innerProjection A p e i)
    (x : alternatingGroup (Fin t)) (hx : x ∈ onLetters (u i)) : a*x*a⁻¹ ∈ onLetters (u i) := by
  rw [← b.image] at hx ⊢
  obtain ⟨_,⟨w,rfl⟩,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := ha
  refine ⟨_,⟨MulAut.conjNormal y.val w,rfl⟩,?_⟩
  let f := e.toMonoidHom.comp (Proper.coord A (p i))
  let z : F.subgroupOf A := ⟨w.val,hw w.property⟩
  change f (y*z*y⁻¹) = f y * f z * (f y)⁻¹
  rw [map_mul,map_mul,map_inv]

theorem recover (ht : 16 ≤ t) (i : I) [DecidablePred (· ∈ innerProjection A p e i)] :
    selected (innerProjection A p e i) = u i := by
  symm
  exact selected_eq _ ht (by rw [b.card]; exact b.survives.toNear.first (by omega))
    (b.contained i) (b.invariant i)

theorem maximal (ht : 16 ≤ t) (i : I) (v : Finset (Fin t))
    (hv : 2^10*t < 2^10*v.card + t) (h : onLetters v ≤ innerProjection A p e i) :
    v ⊆ u i := by
  classical
  rw [← b.recover ht i]
  exact selected_contains _ ht v hv h

end Supports
end GI.Height.Alignment
