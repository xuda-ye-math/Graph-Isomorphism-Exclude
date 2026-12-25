module

public import Isomorphism.LogSquared.FrameRAM.MatrixSocleRead

@[expose] public section

/-! # A simple atom of a product is supported on exactly one factor -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
variable {I : Type} (T : I → Type) [∀ i, Group (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

abbrev coord (i : I) := Pi.evalMonoidHom T i

omit [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)] in
theorem coord_onto (i : I) : Function.Surjective (coord T i) := by
  intro x
  exact ⟨Function.update (1 : ∀ i, T i) i x,Function.update_self _ _ _⟩

theorem free : RadicalFree (∀ i, T i) := by
  intro K hk hs
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  funext i
  have d : K.map (coord T i) = ⊥ := by
    apply (hk.map _ (coord_onto T i)).eq_bot_or_eq_top.resolve_right
    intro he
    have : Function.Surjective ((coord T i).comp K.subtype) := by
      intro y
      obtain ⟨z,hz,hy⟩ := show y ∈ K.map (coord T i) from he.symm ▸ mem_top _
      exact ⟨⟨z,hz⟩,hy⟩
    exact Group.IsPerfect.not_isSolvable _ (Group.isSolvable_of_surjective this)
  exact (Subgroup.map_eq_bot_iff _).mp d hx

variable {T} {x : ∀ i, T i} {i : I}

omit [∀ i, Group.IsPerfect (T i)] in
theorem full (h : x i ≠ 1) : (hull x).map (coord T i) = ⊤ :=
  ((inferInstance : (hull x).Normal).map _ (coord_onto T i)).eq_bot_or_eq_top.resolve_left
    fun e => h ((Subgroup.map_eq_bot_iff _).mp e (GI.Vector.Homogeneous.Split.Atoms.inside x))

theorem silent (h : x i ≠ 1) (hx : MinimalNormal (hull x))
    (j : I) (ne : j ≠ i) : hull x ≤ (coord T j).ker := by
  have f : (coord T j).ker.map (coord T i) = ⊤ := by
    apply top_unique
    intro y _
    refine ⟨Function.update (1 : ∀ i, T i) i y,?_,Function.update_self _ _ _⟩
    exact Function.update_of_ne ne _ _
  have d := GI.Simple.map_inf _ _ _ (full h) f
  have e := (hx.minimal (hull x ⊓ (coord T j).ker) inferInstance inf_le_left).resolve_left (by
    intro hbot
    rw [hbot,Subgroup.map_bot] at d
    exact bot_ne_top d)
  exact e.ge.trans inf_le_right

theorem gate (h : x i ≠ 1) (hx : MinimalNormal (hull x)) (g : ∀ j, T j) :
    g ∈ centralizer (hull x : Set (∀ j, T j)) ↔ g i = 1 := by
  rw [mem_centralizer_iff]
  constructor
  · intro e
    have hc : g i ∈ center (T i) := by
      apply mem_center_iff.mpr
      intro y
      obtain ⟨v,hv,rfl⟩ := show y ∈ (hull x).map (coord T i) from (full h).symm ▸ mem_top _
      exact congrFun (e v hv) i
    rwa [GI.Simple.center_bot,mem_bot] at hc
  intro e v hv
  funext j
  by_cases hj : j = i
  · subst j; simp [e]
  have one : v j = 1 := silent h hx j hj hv
  simp [one]

end Summand

end Node

end GI.LogSquared.FrameRAM
end
