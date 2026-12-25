module

public import GITheory.Abelian.Types.RowsFactors
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# The independently denoted group of a compatible table

Quotient the synchronized lifts by the product of the prescribed
invisible coordinate kernels. Their transport law gives normality.
Every successful synchronized element retains the full denominator.
-/

namespace GI.Abelian.Types.Projection.Rows.Factors

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} {S : p.Rows I}
    [H.Normal] {K : I → Type*} [∀ i, Group (K i)] (D : S.Factors K)

def componentwise : (I → H) →* (∀ i, K i) :=
  MonoidHom.pi fun i => (D.project i).comp (Pi.evalMonoidHom (fun _ => H) i)

theorem componentwise_onto : Function.Surjective D.componentwise := by
  intro u
  choose f hf using fun i => D.onto i (u i)
  exact ⟨f,funext hf⟩

theorem kernel_iff (f : I → H) :
    f ∈ D.componentwise.ker ↔ ∀ i, f i ∈ (D.project i).ker := by
  rw [MonoidHom.mem_ker,funext_iff]
  exact Iff.rfl

def denominator := D.componentwise.ker.map S.separately

theorem invisible (f : I → H) :
    S.separately f ∈ D.denominator ↔ ∀ i, f i ∈ (D.project i).ker := by
  rw [← D.kernel_iff]
  exact ⟨fun ⟨k,hk,he⟩ => S.separately_injective he ▸ hk,fun h => ⟨_,h,rfl⟩⟩

theorem rotated {f : I → H} (hf : f ∈ D.componentwise.ker) (z : S.group) :
    S.rotate z f ∈ D.componentwise.ker := by
  rw [D.kernel_iff]
  intro i
  rw [D.move i (S.atRow z i),S.atRow_top,Rows.rotate,map_inv]
  rw [show ((MulAut.conjNormal (S.atRow z i))⁻¹ : MulAut H)
    (MulAut.conjNormal (S.atRow z i) (f (S.action.act i (S.outer z)))) = _ from
      (MulAut.conjNormal (S.atRow z i)).symm_apply_apply _]
  exact (D.kernel_iff f).mp hf _

instance normal : D.denominator.Normal where
  conj_mem := by
    rintro _ ⟨f,hf,rfl⟩ z
    exact ⟨_,D.rotated hf z,S.rotate_eq z f⟩

theorem inside : D.denominator ≤ S.outer.ker := by
  rintro _ ⟨f,_,rfl⟩
  exact MonoidHom.mem_ker.mpr (S.separately_outer f)

theorem silent_source {w : S.group} (hw : w ∈ S.solutions) : D.denominator ≤ S.source hw := by
  rintro _ ⟨f,hf,rfl⟩
  rw [S.source_iff hw]
  intro i
  rw [← S.atRow_top w i,D.silent i _ _ ((D.kernel_iff f).mp hf i),S.atRow_top]
  exact hw i

abbrev Ambient := S.group ⧸ D.denominator

def denote := QuotientGroup.mk' D.denominator

theorem denote_onto : Function.Surjective D.denote := QuotientGroup.mk'_surjective _

theorem denote_kernel : D.denote.ker = D.denominator := QuotientGroup.ker_mk' _

def top : D.Ambient →* Q := QuotientGroup.lift D.denominator S.outer D.inside

theorem top_denote (z : S.group) : D.top (D.denote z) = S.outer z := rfl

theorem top_onto : Function.Surjective D.top :=
  fun q => ⟨D.denote (S.together (p.lift q)),p.right_inv q⟩

end GI.Abelian.Types.Projection.Rows.Factors
