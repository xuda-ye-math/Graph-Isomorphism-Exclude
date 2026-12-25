module

public import GITheory.Group.Height.Transport

@[expose] public section

/-!
# Intersecting the retained kernels

Inside a normal layer candidate take its derived subgroup and intersect
the kernels of every permitted simple test. The ambient subgroup is
normal because the test is invariant under conjugation.
-/

namespace GI.Height

open Function

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {F : Subgroup G} [F.Normal] {j : ℕ}

def retained (j : ℕ) (F : Subgroup G) [F.Normal] : Subgroup F where
  carrier := {x | x ∈ commutator F ∧
    ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] (p : F →* T),
      Surjective p → Paid j p → p x = 1}
  one_mem' := ⟨Subgroup.one_mem _,fun _ _ _ _ _ p _ _ => p.map_one⟩
  mul_mem' {x y} hx hy := ⟨Subgroup.mul_mem _ hx.1 hy.1,fun T _ _ _ _ p hp ha => by
    rw [map_mul,hx.2 T p hp ha,hy.2 T p hp ha,mul_one]⟩
  inv_mem' {x} hx := ⟨Subgroup.inv_mem _ hx.1,fun T _ _ _ _ p hp ha => by
    rw [map_inv,hx.2 T p hp ha,inv_one]⟩

def cut (j : ℕ) (F : Subgroup G) [F.Normal] : Subgroup G :=
  (retained j F).map F.subtype

theorem mem_cut {x : F} : x.val ∈ cut j F ↔ x ∈ retained j F :=
  Subgroup.mem_map_iff_mem F.subtype_injective

instance cut_normal (j : ℕ) (F : Subgroup G) [F.Normal] : (cut j F).Normal where
  conj_mem := by
    rintro _ ⟨x,hx,rfl⟩ g
    change (MulAut.conjNormal g x : F).val ∈ cut j F
    apply mem_cut.mpr
    refine ⟨Subgroup.map_derivedSeries_le_derivedSeries (MulAut.conjNormal g).toMonoidHom 1
      ⟨x,hx.1,rfl⟩,?_⟩
    intro T _ _ _ _ p hp ha
    exact hx.2 T (p.comp (MulAut.conjNormal g).toMonoidHom)
      (hp.comp (MulAut.conjNormal g : MulAut F).surjective) (ha.conjugate g)

theorem cut_le (j : ℕ) (F : Subgroup G) [F.Normal] : cut j F ≤ F :=
  Subgroup.map_subtype_le _

theorem cut_detected (f : G →* H) (hf : Surjective f) [hn : (F.map f).Normal]
    (he : f.ker = cut j F) : Detected j (F.map f) := by
  let q := f.subgroupMap F
  have hq : Surjective q := f.subgroupMap_surjective F
  have hk : q.ker = retained j F := by
    ext x
    rw [← mem_cut,← he]
    exact ⟨fun hx => congrArg Subtype.val (MonoidHom.mem_ker.mp hx),
      fun hx => MonoidHom.mem_ker.mpr (Subtype.ext hx)⟩
  intro y hy hne
  have hm : (commutator F).map q = commutator (F.map f) := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hq,commutator_def]
  rw [← hm] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  have hw : ∃ (T : Type) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T)
      (_ : Group.IsPerfect T) (p : F →* T), Surjective p ∧ Paid j p ∧ p x ≠ 1 := by
    by_contra! ha
    exact hne (MonoidHom.mem_ker.mp (hk.ge ⟨hx,
      fun T a b c d p hp hh => ha T a b c d p hp hh⟩))
  obtain ⟨T,a,b,c,d,p,hp,ha,hu⟩ := hw
  have hle : q.ker ≤ p.ker := fun _ hz => (hk.le hz).2 T p hp ha
  obtain ⟨u,heq⟩ := Simple.descend q hq p hle
  have hs : Surjective u := by
    intro t
    obtain ⟨z,rfl⟩ := hp t
    exact ⟨q z,heq z⟩
  have he' : u.comp q = p := MonoidHom.ext heq
  exact ⟨T,a,b,c,d,u,hs,Paid.descend f hf (he'.symm ▸ ha),by rwa [heq]⟩

end GI.Height


