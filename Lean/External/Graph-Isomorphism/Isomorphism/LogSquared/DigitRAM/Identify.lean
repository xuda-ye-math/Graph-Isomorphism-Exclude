module

public import Isomorphism.LogSquared.DigitRAM.Roots

@[expose] public section

/-! # Use membership in the power denominator to compare two lifted points -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.DigitRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Tables.Fixed GI.LogSquared.Cyclic GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace Basis
variable {d : ℕ} (J : TopBase d) (m p : ℕ)

theorem same (g h : J.cover.group) :
    J.cover.group.subtype g * (J.cover.group.subtype h)⁻¹ ∈
      listGroup ((J.relations (m*p)).map J.cover.group.subtype) ↔
    π J m p g = π J m p h := by
  rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem J.cover.group.subtype_injective]
  have kernel : listGroup (J.relations (m*p)) = (π J m p).ker :=
    (J.powerCover (m*p)).denominator_generated.trans (J.powerCover (m*p)).ker_project.symm
  rw [kernel,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]

theorem equal (g h : U J m) :
    perm J m g * (perm J m h)⁻¹ ∈
      listGroup ((J.relations (m*p)).map J.cover.group.subtype) ↔
    (action J m p).act 1 g = (action J m p).act 1 h := by
  change _ ↔ 1 * project J m p g = 1 * project J m p h
  rw [one_mul,one_mul]
  exact (same J m p _ _).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

variable {δ m p : α → ℕ} {T : ∀ i, TopBase (δ i)}
    (hn : Num Γ (fun i => (T i).degree))
    (rels : PermList Γ (fun i => ((T i).relations (m i*p i)).map (T i).cover.group.subtype))

include hn rels in
theorem test :
    First.Affine.Chart.Seed.Matches Γ (fun i => action (T i) (m i) (p i)) (fun _ => 1)
      (fun i => perm (T i) (m i)) := by
  intro β Δ e r hr g h ha hb
  have a := hn.pull e r hr
  have b : PermList Δ (fun i =>
      ((T (e i)).relations (m (e i)*p (e i))).map (T (e i)).cover.group.subtype) :=
    Word.pull rels e r hr
  apply (b.member (ha.mul (hb.inv a) a) a).congr
  exact fun i => congrArg bit (propext (equal _ _ _ (g i) (h i)))

include hn rels in
theorem enumerate (hm : Num Γ m) (hp : Num Γ p) (prime : ∀ i, (p i).Prime)
    (hl : PermList Γ (fun i => (T i).cyclicLifts.map (T i).cover.group.subtype)) :
    PermList Γ (fun i => (roots (T i) (m i) (p i)).map (perm (T i) (m i))) := by
  let : ∀ i, DecidableEq (layer (T i) (m i) (p i)) := fun i => equality _ _ _
  refine stages (G := fun i => ↥(U (T i) (m i))) (X := fun i => ↥(layer (T i) (m i) (p i)))
    (fun i => action (T i) (m i) (p i)) (fun _ => 1) (fun i => perm (T i) (m i))
    (fun i => lift (T i) (m i)) hn hp ?_ (fun i => small _ _ _ (prime i)) (test hn rels)
  have a := hl.map (f := fun i g => g ^ m i) ((hl.entries hn).power (hn.liftFin _) (hm.liftFin _))
  apply Word.congr a
  intro i
  apply congrArg (Codec.permutation _).list.put
  change _ = (lift _ _).map ((T i).cover.group.subtype ∘ (U (T i) (m i)).subtype)
  rw [← List.map_map,list,powers]
  simp only [List.map_map,Function.comp_def,map_pow]

end Basis

end GI.LogSquared.DigitRAM
end
