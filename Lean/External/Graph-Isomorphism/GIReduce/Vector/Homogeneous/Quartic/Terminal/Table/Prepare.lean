module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Cells
public import GIReduce.Table.Primitive.Exhaustive

@[expose] public section

/-!
# The row hierarchy under a hidden kernel

The scan enumerates all short blocks by their image order, and also
covers every image below the primitive solver's cutoff. Its threshold
depends on the true degree alone.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed

variable {G L : Type} [Group G] [Group L] {d k s m n : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (t : Tables.Input G) (p : Layer ρ σ)
    (a : Fin m) (c : Cells G n) (u : G)

def root : Scope R G where
  embed := MonoidHom.id _
  back := id
  inverse _ := rfl
  gens := R.gens
  generated := R.generated

def aligned : Aligned G := ⟨n,m,ρ,σ,p,a,u,c⟩

include p in
theorem parent_fixed (hf : μ.ker ≤ ρ.toPerm.ker) : μ.ker ≤ σ.toPerm.ker := by
  intro g hg
  apply (σ.ker_iff_fixed g).mpr
  intro i
  obtain ⟨x,rfl⟩ := p.covers i
  rw [← p.respects,(ρ.ker_iff_fixed g).mp (hf hg)]

theorem child_fixed (hf : μ.ker ≤ ρ.toPerm.ker) :
    μ.ker.comap (σ.stabilizer a).subtype ≤ (p.children a).action.toPerm.ker := by
  intro g hg
  apply ((p.children a).action.ker_iff_fixed g).mpr
  intro i
  apply (p.children a).injective
  rw [(p.children a).equivariant]
  exact (ρ.ker_iff_fixed g.val).mp (hf hg) _

theorem child_class (hg : GammaHat d L) (hf : μ.ker ≤ ρ.toPerm.ker) :
    GammaHat d (p.children a).action.toPerm.range := by
  let q := μ.comp (σ.stabilizer a).subtype
  let π := (p.children a).action.toPerm
  have hk : q.ker ≤ π.rangeRestrict.ker := by
    rw [π.ker_rangeRestrict]
    exact child_fixed p a hf
  obtain ⟨f,ho,_⟩ := Simple.descend_range q _ π.rangeRestrict_surjective hk
  exact GammaHat.of_surjective f ho (hg.subgroup _)

theorem inside (hf : μ.ker ≤ ρ.toPerm.ker) :
    μ.ker ≤ ((aligned p a c u).nested (root R)).embed.range :=
  fun g hg => ⟨⟨g,(σ.ker_iff_fixed g).mp (parent_fixed p hf hg) a⟩,rfl⟩

theorem restricted (hc : Compatible ρ (entries c)) (hv : Rows μ.ker c) :
    Rows (μ.ker.comap ((aligned p a c u).nested (root R)).embed)
      ((aligned p a c u).restricted (root R)) := by
  intro i j g z hg hz
  rw [(aligned p a c u).restricted_iff _ hc] at hg ⊢
  rw [Subgroup.coe_mul,mul_assoc]
  exact hv _ _ hg hz

def cap (d N : ℕ) := max (GI.Quartic.requestScale d) ((imageCap 10).eval (Scales.mk d).P N)

def scan (d : ℕ) :=
  Image.list (p.children a).action (Layer.stabilizerList R σ a) (cap d (t.measure R))

def block (hn : n ≤ t.rows) (hp : (p.children a).action.Primitive)
    (hg : GammaHat d L) (hf : μ.ker ≤ ρ.toPerm.ker) (h : scan R t p a d = none) :
    Block d (t.measure R) (σ.stabilizer a) where
  size := t.min_measure R
  b := (p.children a).points.length
  rows := (p.count_le _).trans (hn.trans (by have := t.header R; omega))
  action := (p.children a).action
  primitive := hp
  bounded := child_class p a hg hf
  large := by
    by_contra! hs
    exact (Image.overflow _ _ h).not_ge ((Image.range_card _).trans
      ((Nat.factorial_le hs).trans ((GI.Quartic.factorial_le_request d).trans (le_max_left _ _))))
  order := lt_of_le_of_lt (le_max_right _ _) (Image.overflow _ _ h)

end GI.Vector.Homogeneous.Terminal.Row
