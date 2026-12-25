module

public import GIReduce.Vector.Affine.Frame
public import GITheory.Vector.Affine.Translations

@[expose] public section

/-!
# Correcting generators in the full-translation case

Multiply each generator on the right by a translation cancelling its
displacement. The corrected generators still cover the quotient by the
normal translation subgroup. Adding the translation kernel therefore generates
the entire stabilizer. One more additive preimage supplies both this
kernel and a representative for the requested fiber.
-/

namespace GI.Vector.Affine.Correction

open GI.FiniteAlgebra Transport

variable {G V : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V]
    (ρ : LinearRight (ZMod p) G V) (f : G → V) (hf : ρ.Cocycle f)
    {J : Subgroup G} [J.Normal] (hj : Kills ρ J)
    (s : List G) (hs : listGroup s = ⊤)

section Lift

variable (c : G → J) (k : List (J))

def corrected : List G :=
  (s.map fun g => g * (c g).val) ++ k.map (J).subtype

omit [J.Normal] in
theorem corrected_length : (corrected s c k).length = s.length + k.length := by
  simp [corrected]

include hs hf hj in
theorem corrected_exact (hc : ∀ g, f (c g).val = - f g)
    (hk : ∀ n : J, n ∈ listGroup k ↔ f n.val = 0) :
    listGroup (corrected s c k) = ρ.cocycleKernel f hf := by
  let H := listGroup (corrected s c k)
  have h₁ : H ≤ ρ.cocycleKernel f hf := by
    unfold H
    rw [corrected,listGroup_append,listGroup_map]
    apply sup_le
    · apply (Subgroup.closure_le _).mpr
      intro z hz
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
      change f (g * (c g).val) = 0
      rw [translated ρ f hf J hj _ (c g).property,hc,add_neg_cancel]
    · rintro _ ⟨n,hn,rfl⟩
      exact (hk n).mp hn
  have h₂ : H ⊔ J = ⊤ := by
    apply top_unique
    rw [← hs]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    exact Subgroup.mem_sup_of_normal_right.mpr
      ⟨g * (c g).val,Subgroup.subset_closure (List.mem_append_left _
        (List.mem_map.mpr ⟨g,hg,rfl⟩)), (c g).val⁻¹,
          (J).inv_mem (c g).property,mul_inv_cancel_right _ _⟩
  refine le_antisymm h₁ ?_
  intro g hg
  obtain ⟨h,hh,n,hn,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ H ⊔ J from h₂.symm ▸ Subgroup.mem_top _)
  have h₃ := (ρ.cocycleKernel f hf).mul_mem ((ρ.cocycleKernel f hf).inv_mem (h₁ hh)) hg
  rw [inv_mul_cancel_left] at h₃
  apply H.mul_mem hh
  have hle : (listGroup k).map (J).subtype ≤ H := by
    unfold H corrected
    rw [listGroup_append,listGroup_map]
    exact le_sup_right
  exact hle ⟨⟨n,hn⟩,(hk _).mpr h₃,rfl⟩

end Lift

variable (L : V → Option (GeneratorCoset (J)))
    (hl : ∀ v, answers (L v) = {n | f n.val = v})
    (hu : ∀ v, ∃ n ∈ J, f n = v)

def correction (g : G) : J := ((L (- f g)).map GeneratorCoset.rep).getD 1

def full (v : V) : Option (GeneratorCoset G) :=
  (L v).map fun b => ⟨corrected s (correction f L) b.generators,b.rep.val⟩

include hl hu

omit [J.Normal] in
include hf hj in
theorem translate_spec (v : V) :
    ∃ b, L v = some b ∧ f b.rep.val = v ∧
      ∀ n : J, n ∈ listGroup b.generators ↔ f n.val = 0 := by
  have he := hl v
  cases hb : L v with
  | none =>
    obtain ⟨n,hn,hv⟩ := hu v
    have h : (⟨n,hn⟩ : J) ∈ answers (L v) := he.symm ▸ hv
    rw [hb] at h
    exact False.elim h
  | some b =>
    rw [hb] at he
    have hr : f b.rep.val = v := by
      change b.rep ∈ {n : J | f n.val = v}
      rw [← he]
      change b.rep * b.rep⁻¹ ∈ listGroup b.generators
      rw [mul_inv_cancel]
      exact Subgroup.one_mem _
    refine ⟨b,rfl,hr,fun n => ?_⟩
    have hn := Set.ext_iff.mp he (n*b.rep)
    change n * b.rep * b.rep⁻¹ ∈ listGroup b.generators ↔ f (n.val*b.rep.val) = v at hn
    rw [mul_inv_cancel_right,translated ρ f hf J hj _ b.rep.property,hr,add_eq_right] at hn
    exact hn

include hs hf hj in
theorem full_exact (v : V) : answers (full f s L v) = {g | f g = v} := by
  have hc (g : G) : f (correction f L g).val = -f g := by
    obtain ⟨b,hb,he,_⟩ := translate_spec ρ f hf hj L hl hu (-f g)
    rw [correction,hb]
    exact he
  obtain ⟨b,hb,he,hk⟩ := translate_spec ρ f hf hj L hl hu v
  rw [full,hb,Option.map_some]
  ext g
  change g * b.rep.val⁻¹ ∈ listGroup (corrected s (correction f L) b.generators) ↔ f g = v
  rw [corrected_exact ρ f hf hj s hs _ _ hc hk,ρ.mem_cocycleKernel,ρ.cocycle_fiber f hf,he]

end GI.Vector.Affine.Correction
