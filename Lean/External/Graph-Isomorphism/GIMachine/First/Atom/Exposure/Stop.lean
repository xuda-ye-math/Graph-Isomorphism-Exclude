module

public import GIMachine.First.Atom.Faithful
public import GIMachine.First.Atom.Finder

@[expose] public section

/-!
# Exposure through an injective quotient map

When the denominator is trivial, its orbits are singletons.
The kernel of the action on those orbits is also trivial, so
the outside test in the exposure algorithm fails immediately.
-/

namespace GI.RAM.First.Atom.Exposure

open GI.Service

structure Data where
  G : Type
  T : Type
  [group : Group G]
  [target : Group T]
  [eqG : DecidableEq G]
  [nontrivial : Nontrivial T]
  n : ℕ
  D : Domain G (Fin n)
  order : D.points = List.finRange n
  s : List G
  generated : listGroup s = ⊤
  φ : G →* T
  onto : Function.Surjective φ
  kernel : φ.ker = ⊥
  t : List G
  denominator : listGroup t = φ.ker

attribute [instance] Data.group Data.target Data.eqG Data.nontrivial

namespace Data

variable (u : Data)

def partition := u.D.orbits u.φ u.t u.denominator

theorem related (x y : Fin u.n) : u.partition.r x y ↔ x = y := by
  constructor
  · rintro ⟨g,hg,he⟩
    rw [u.kernel,Subgroup.mem_bot] at hg
    exact (u.D.ρ.act_one x).symm.trans (hg ▸ he)
  rintro rfl
  exact ⟨1,u.φ.ker.one_mem,u.D.ρ.act_one _⟩

theorem exact_kernel : u.D.orbitKernel u.φ = u.φ.ker := by
  apply le_antisymm _ (u.D.ker_le_orbitKernel _)
  intro g hg
  have h := (u.D.orbitKernel_iff u.φ g).mp hg
  rw [u.kernel,Subgroup.mem_bot]
  apply u.D.faithful
  rw [map_one,← MonoidHom.mem_ker,u.D.ρ.ker_iff_fixed]
  exact fun x => (u.related _ _).mp (h x)

theorem outside : u.D.outside (u.partition.kernel u.s) u.t = none := by
  cases he : u.D.outside (u.partition.kernel u.s) u.t with
  | none => rfl
  | some g =>
    have hg := u.D.outside_some _ _ he
    rw [u.partition.kernel_eq u.s u.generated,u.denominator] at hg
    exact False.elim (hg.2 (u.exact_kernel.le hg.1))

theorem proper : u.φ.ker ≠ ⊤ := by
  intro he
  obtain ⟨a,ha⟩ := exists_ne (1 : u.T)
  obtain ⟨g,rfl⟩ := u.onto a
  exact ha (MonoidHom.mem_ker.mp (he.symm ▸ Subgroup.mem_top g))

theorem subnormal : u.φ.range.IsSubnormal := by
  rw [MonoidHom.range_eq_top_of_surjective _ u.onto]
  exact Subgroup.IsSubnormal.top

def model := u.partition.exposure u.s u.generated u.φ u.proper u.subnormal u.exact_kernel

theorem stops :
    u.D.expose u.s u.generated u.φ u.onto u.t u.denominator = u.model := by
  rw [Domain.expose,Domain.exposeAux]
  split
  · rfl
  rename_i g he
  exact (Option.some_ne_none g (he.symm.trans u.outside)).elim

end Data
end GI.RAM.First.Atom.Exposure
