module

public import GIReduce.Bound.Ordinary.Elementary.Independent
public import GITheory.Vector.Affine.Constituents
public import Mathlib.RingTheory.SimpleRing.Basic

@[expose] public section

/-!
# A nonzero stable subspace detects every slot operator

Enlarge a stable subspace by all its images under the commutant.
The enlargement is stable under the layer algebra. Restriction to
it is injective by simplicity, and acting group elements that agree
on the original subspace agree on its enlargement as well.
-/

namespace GI.Vector.Source

open GI.FiniteAlgebra GI.Vector.Affine Module

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V) (W : Submodule F V)

def envelope : Submodule F V :=
  ⨆ C : ρ.intertwiners ⊤, W.map C.val

theorem envelope_mem (C : ρ.intertwiners ⊤) (v : V) (hv : v ∈ W) :
    C.val v ∈ envelope ρ W :=
  (le_iSup (fun C : ρ.intertwiners ⊤ => W.map C.val) C) ⟨v,hv,rfl⟩

theorem le_envelope : W ≤ envelope ρ W := fun v hv => envelope_mem ρ W 1 v hv

theorem envelope_preserved (T : End F V)
    (hT : ∀ (C : ρ.intertwiners ⊤) v, v ∈ W → T (C.val v) ∈ envelope ρ W) :
    ∀ v ∈ envelope ρ W, T v ∈ envelope ρ W := by
  have h : envelope ρ W ≤ (envelope ρ W).comap T := by
    apply iSup_le
    rintro C _ ⟨v,hv,rfl⟩
    exact hT C v hv
  exact fun _ hv => h hv

theorem interchange (C : ρ.intertwiners ⊤) (g : G) (v : V) :
    ρ.act g (C.val v) = C.val (ρ.act g v) :=
  LinearMap.congr_fun ((ρ.intertwines_iff _ _).mp C.property g (Subgroup.mem_top _)) v

theorem envelope_stable {U : Subgroup G} (hw : StableOn ρ U W)
    {T : End F V} (ht : T ∈ ρ.layerAlgebra U) :
    ∀ v ∈ envelope ρ W, T v ∈ envelope ρ W := by
  induction ht using Algebra.adjoin_induction with
  | mem T ht =>
    apply envelope_preserved
    intro C v hv
    rcases ht with ht | ⟨g,rfl⟩
    · exact envelope_mem ρ W (⟨T,ht⟩ * C) v hv
    · rw [interchange]
      exact envelope_mem ρ W C _ (hw g.val g.property v hv)
  | algebraMap a => exact fun v hv => (envelope ρ W).smul_mem a hv
  | add T S _ _ ih jh => exact fun v hv => (envelope ρ W).add_mem (ih v hv) (jh v hv)
  | mul T S _ _ ih jh => exact fun v hv => ih _ (jh v hv)

def restriction {U : Subgroup G} (hw : StableOn ρ U W) :
    ρ.layerAlgebra U →+* End F ↥(envelope ρ W) where
  toFun T := T.val.restrict (envelope_stable ρ W hw T.property)
  map_one' := LinearMap.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext rfl
  map_zero' := LinearMap.ext fun _ => Subtype.ext rfl
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext rfl

theorem layer_faithful {U : Subgroup G} (hs : IsSimpleRing (ρ.layerAlgebra U))
    (hn : W ≠ ⊥) (hw : StableOn ρ U W) (u v : U)
    (he : ∀ w ∈ W, ρ.left u.val w = ρ.left v.val w) :
    ρ.left u.val = ρ.left v.val := by
  have h : envelope ρ W ≤ LinearMap.ker (ρ.act u.val⁻¹ - ρ.act v.val⁻¹) := by
    apply iSup_le
    rintro C _ ⟨w,hw,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,interchange,interchange,sub_eq_zero]
    exact congrArg C.val (he w hw)
  let : Nontrivial ↥(envelope ρ W) := Submodule.nontrivial_iff_ne_bot.mpr
    (fun hz => hn (bot_unique ((le_envelope ρ W).trans hz.le)))
  let a (g : U) : ρ.layerAlgebra U := ⟨_,ρ.layer_mem (U.inv_mem g.property)⟩
  have ha : a u = a v := by
    apply (restriction ρ W hw).injective
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact sub_eq_zero.mp (h w.property)
  exact LinearEquiv.ext fun w => LinearMap.congr_fun (congrArg Subtype.val ha) w

end GI.Vector.Source
