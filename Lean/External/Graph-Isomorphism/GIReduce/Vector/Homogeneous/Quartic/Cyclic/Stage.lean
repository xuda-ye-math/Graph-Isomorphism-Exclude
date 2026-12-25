module

public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Centralizer
public import GITheory.Vector.Homogeneous.Quartic.Growth.Orbit.Index
public import GITheory.Vector.Homogeneous.Quartic.Growth.Separation.Index

@[expose] public section

/-!
# Class-two search with explicit orbit bounds

A stage stores full preimage lists for E and Z(E). Homogeneity of the
current center bounds each orbit for computing C_K(E) by u⁵. After a
strict extension, the previous scalar algebra bounds the orbits for the
new center by u², before testing homogeneity at that new center.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Quartic GI.Abelian.Types Subgroup

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

structure CoreSearch where
  E : Subgroup A.top.ker
  stage : CoreStage A.top.ker E
  rows : A.CoreRows E
  base : A.CoreRows (innerCenter E)

structure CoreRadical (E : Subgroup A.top.ker) where
  R : Subgroup A.top.ker
  info : InnerRadical A.top.ker E R
  rows : A.CoreRows R

namespace CoreSearch

variable {A} (s : A.CoreSearch)

abbrev OneType := Subsingleton (Index A.linear ((innerCenter s.E).map A.top.ker.subtype))

theorem normal : s.E.Normal := Normal.of_map_subtype s.stage.stable

theorem abelian : IsMulCommutative (innerCenter s.E) :=
  le_centralizer_iff_isMulCommutative.mp (inf_le_right.trans (centralizer_le inf_le_left))

theorem outer_bound (h : s.OneType) (x : A.top.ker) (hx : x ∈ s.E) :
    Nat.card (Set.range fun k : A.top.ker => k⁻¹*x*k) ≤ u^5 := by
  obtain ⟨M,hf,hu⟩ := A.model
  have := M.finite
  have := M.simple.nontrivial
  have := s.normal
  have := s.abelian
  have : (innerCenter s.E).Normal := Normal.of_map_subtype s.stage.center_normal
  have hi := scalar_injective (σ := M.σ) M.action_simple
    (M.one_type_map (innerCenter s.E) h) (fun _ => rfl)
  obtain ⟨R,_,_,φ,hφ⟩ := scalar_map M.σ hf _ hi
  have := isCyclic_of_injective_ringHom φ hφ
  have hc := scalar_index_le M.σ hf _ hi
  have hq := scalar_layer M.σ hf _ hi s.E inf_le_left inf_le_right
    (le_inf (commutator_le_left _ _) s.stage.central) le_rfl
  rw [hu] at hc hq
  exact growth_orbit (innerCenter s.E) s.E inf_le_left inf_le_right le_rfl hc hq x hx

theorem inner_bound (h : s.OneType) (L : Subgroup A.top.ker) (hl : innerCenter s.E ≤ L)
    (hc : innerCenter s.E ≤ centralizer (L : Set A.top.ker)) (hd : ⁅L,L⁆ ≤ innerCenter s.E)
    (x : A.top.ker) (hx : x ∈ L) :
    Nat.card (Set.range fun k : L => k.val⁻¹*x*k.val) ≤ u^2 := by
  obtain ⟨M,hf,hu⟩ := A.model
  have := M.finite
  have := M.simple.nontrivial
  have := s.abelian
  have : (innerCenter s.E).Normal := Normal.of_map_subtype s.stage.center_normal
  have hi := scalar_injective (σ := M.σ) M.action_simple
    (M.one_type_map (innerCenter s.E) h) (fun _ => rfl)
  have hq := center_layer_card M.σ hf _ hi L hl hc hd
  rw [hu] at hq
  exact (inner_orbit L x hx).trans hq

variable [DecidableEq P]

def initial (A : Relative N u w t) (l : List N.G) (hl : listGroup l = A.denote.ker) :
    A.CoreSearch where
  E := ⊥
  stage := CoreStage.initial _
  rows := CoreRows.zero A l hl
  base := by
    let z := CoreRows.zero A l hl
    exact ⟨z.gens,by rw [z.generated,innerCenter,bot_inf_eq],z.short⟩

def central (h : s.OneType) : A.CoreRows (centralizer (s.E : Set A.top.ker)) :=
  s.rows.centralAll (u^5) (s.outer_bound h)

variable (r : A.CoreRadical s.E)

def check : ℕ → Bool := r.rows.test r.info.stable s.base s.stage.center_normal

theorem check_iff (j : ℕ) : s.check r j ↔ term r.R j ≤ innerCenter s.E :=
  r.rows.test_iff _ s.base _ j

theorem stop (he : s.check r 0) : RelativeCore A.top.ker (innerCenter s.E) s.E := by
  apply s.stage.finish r.info
  have ht := (s.check_iff r 0).mp he
  rwa [term_zero] at ht

def advance (h : s.OneType) (he : ¬ s.check r 0) :
    {v : A.CoreSearch // Nat.log 2 v.E.index < Nat.log 2 s.E.index} := by
  let j := cutoff (s.check r) (Fintype.card P ^ 2)
  let D := term r.R j
  have hg := derived_growth s.stage r.info A.kernel_size (s.check r) (s.check_iff r)
    (Bool.eq_false_iff.mpr he)
  let y : A.CoreRows (s.E ⊔ D) :=
    s.rows.join (r.rows.step r.info.stable j) (r.rows.step_image r.info.stable j)
  let z := y.central y (u^2) (s.inner_bound h _ hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2)
  exact ⟨⟨_,hg.1,y,z⟩,log_index_drop hg.2.1⟩

end CoreSearch

end GI.Vector.Homogeneous.Relative
