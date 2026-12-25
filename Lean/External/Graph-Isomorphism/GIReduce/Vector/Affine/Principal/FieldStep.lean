module

public import GIReduce.Vector.Affine.Principal.Restriction

@[expose] public section

/-!
# Computing a restriction through a larger normalized field

Automorphisms are compared only on a supplied spanning list of D. The regular
orbit search has fuel equal to the original prime-field dimension.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

theorem restrict_short (N : Frame.{0,0} p P d) (s : List N.G) :
    (N.restrict s).gens.length = s.length := by
  simp only [restrict,Transport.asMembers,List.length_map,List.length_attach]

theorem trivial_conjugate (N : Frame.{0,0} p P d)
    {g : N.G} (hg : g ∈ N.action.left.ker) (T : End (ZMod p) N.V) :
    N.action.onEnd.act g T = T := by
  have he : N.action.act g = 1 := LinearMap.ext ((N.action.left_eq_one _).mp hg)
  rw [N.action.conjugate_fixed,he,one_mul,mul_one]

variable {D : Subalgebra (ZMod p) (End (ZMod p) N.V)}
    (hd : N.action.Normalizes D) (hf : IsField D) (hlt : N.action.intertwiners ⊤ < D)
    (hs : N.action.Simple) (hn : 0 < N.dimension)

include hf hlt hs hn in
theorem field_image_size :
    Nat.card (N.action.fieldAction hd).range ≤ N.dimension := by
  have he := N.commutant_field hs hn
  have hi := N.action.field_index hd he hf hlt.le
  let _ : Field (N.action.intertwiners ⊤) := he.toField
  let _ : Field D := hf.toField
  have : Nontrivial N.V := N.dimension_pos_iff.mp hn
  have : Finite (End (ZMod p) N.V) := Finite.of_injective
    (fun T : End (ZMod p) N.V => (T : N.V → N.V)) LinearMap.coe_injective
  rw [← Subgroup.index_ker,N.dimension_eq]
  exact (Nat.le_mul_of_pos_right _ finrank_pos).trans (hi.trans (Solvable.dimension_le D))

def fieldStepOfList (s : List N.G) (hL : listGroup s = (N.action.fieldAction hd).ker)
    (hS : s.length ≤ Fintype.card P ^ 2)
    (hf : IsField D) (hlt : N.action.intertwiners ⊤ < D)
    (hs : N.action.Simple) (hn : 0 < N.dimension) : N.StrictRestriction where
  child := N.restrict s
  embed := (listGroup s).subtype
  faithful := (listGroup s).subtype_injective
  compatible _ := rfl
  points := rfl
  short := (N.restrict_short s).le.trans (hS.trans (le_max_right _ _))
  narrow := le_rfl
  project := LinearMap.id
  onto := Function.surjective_id
  equivariant _ _ := rfl
  kernel := by
    erw [Subgroup.range_subtype,hL]
    intro g hg
    exact (N.action.fieldAction_ker hd g).mpr (fun T _ => N.trivial_conjugate hg T)
  simple := by
    intro U hu
    apply N.action.simple_on_ker hd hf hlt.le hs U
    exact fun g hg v hv => hu ⟨g,hL.ge hg⟩ ⟨v,hv,rfl⟩
  positive := hn
  weight := by
    erw [Subgroup.range_subtype]
    exact N.action.weight_field hd hf (N.commutant_field hs hn) hlt.le hL
      (N.restrict s).action (fun _ => rfl)
  strict := by
    erw [Subgroup.range_subtype,hL]
    exact N.action.field_index_two hd hlt

variable (a : Coordinates (ZMod p) D)

@[instance_reducible] def decideAutomorphism : DecidableEq (D ≃ₐ[ZMod p] D) :=
  let _ := a.decEq
  fun f g => decidable_of_iff (a.gens.all fun x => decide (f x = g x)) (by
    simp only [List.all_eq_true,decide_eq_true_eq]
    refine ⟨fun h => ?_,fun h _ _ => h ▸ rfl⟩
    have he : f.toLinearMap = g.toLinearMap := by
      apply sub_eq_zero.mp
      apply LinearMap.ker_eq_top.mp
      apply top_unique
      rw [← a.spans]
      apply Submodule.span_le.mpr
      intro x hx
      exact sub_eq_zero.mpr (h x hx)
    exact AlgEquiv.ext (fun x => LinearMap.congr_fun he x))

variable [DecidableEq P]

def fieldStep (hd : N.action.Normalizes D) (hf : IsField D)
    (hlt : N.action.intertwiners ⊤ < D) (hs : N.action.Simple) (hn : 0 < N.dimension)
    (a : Coordinates (ZMod p) D) : N.StrictRestriction :=
  let _ := decideAutomorphism a
  let q := N.action.fieldAction hd
  let hm := field_image_size hd hf hlt hs hn
  fieldStepOfList hd (SmallImage.kernel q N.gens N.generated N.dimension hm N.domain)
    (SmallImage.kernel_eq _ _ _ _ _ _) (SmallImage.kernel_short _ _ _ _ _ _) hf hlt hs hn

end GI.Vector.Affine.Frame
