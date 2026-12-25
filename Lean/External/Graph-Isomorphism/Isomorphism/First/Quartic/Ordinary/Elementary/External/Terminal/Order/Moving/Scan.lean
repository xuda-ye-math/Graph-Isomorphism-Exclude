module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Route
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Lift

@[expose] public section

/-!
# Stabilizers and transports on active slots

For a fixed label, the group may be a proper subgroup of the
original group. The orbital scan uses its own generating set.
Local matrix groups instead use the entire slot stabilizer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)


open GI.Vector.Coordinates OrbitScan GI.FiniteAlgebra.Transport

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

include h ha

theorem activeMoves :
    Moves Γ u (fun i => (C i).activePerm) (fun i => (C i).activeRows) a := by
  intro β Δ e inc g hg
  have hw := h.weaken inc
  have he := hw.activePerm (fun z => a (e z)) (ha.weaken inc) (fun z => (g z)⁻¹)
    (Word.congr (hg.inv hw.data.degree) fun _ => by simp only [map_inv])
  obtain ⟨k,hk,eq⟩ := he
  exact ⟨k,hk,fun z => by simpa only [RightAction.ofPerm_act,map_inv] using eq z⟩

theorem activeScan (H : ∀ i, Subgroup (M i).G) (s : ∀ i, List (H i))
    (hs : ∀ i, listGroup (s i) = ⊤)
    (hgens : PermList Γ (fun i => (s i).map ((u i).comp (H i).subtype))) :
    let O := fun i => SlotOrbit.scan ((C i).activePerm.comp (H i).subtype) (s i) (hs i)
      (C i).activeRows (C i).activeRows_spec.full
    Spectral.At Γ (fun i => (C i).activeRows) (fun i => (O i).anchor (a i)) ∧
    Scan.Table Γ (fun i => u i ((O i).transport (a i)).val) := by
  let v := fun i => (u i).comp (H i).subtype
  let π := fun i => (C i).activePerm.comp (H i).subtype
  have hm : Moves Γ v π (fun i => (C i).activeRows) a := by
    intro β Δ e inc g hg
    exact h.activeMoves a ha e inc (fun z => (g z).val) hg
  have ord := fun i => (C i).activeRows_spec
  exact ⟨OrbitScan.anchor (π := π) (a := a) (u := v) hm ord h.data.degree h.activeLength s hgens,
    OrbitScan.transport (π := π) (a := a) (u := v) hm ord h.data.degree h.activeLength s hgens⟩

theorem activeStabilizer :
    PermList Γ (fun i =>
      (Sift.stabilizerList (RightAction.ofPerm (C i).activePerm) (a i) (M i).gens).map (u i)) :=
  (OrbitScan.transversal (π := fun i => (C i).activePerm) (a := a) (u := u)
    (h.activeMoves a ha) (fun i => (C i).activeRows_spec) h.data.degree h.activeLength
    (fun i => (M i).gens) h.data.perms).2

variable [∀ i, Nontrivial (M i).V]

theorem activeGens :
    PermList Γ (fun i => ((Join.moving (π := (C i).activePerm)
      ((C i).refined (M i).powerBase.K)).slotGens (a i) (M i).gens (M i).generated).map
        (fun g => u i g.val)) := by
  apply Word.congr (h.activeStabilizer a ha)
  intro i
  apply congrArg (Codec.permutation _).list.put
  unfold TensorMotion.slotGens asMembers
  dsimp only
  erw [List.map_map]
  exact (List.attach_map_val (f := u i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

