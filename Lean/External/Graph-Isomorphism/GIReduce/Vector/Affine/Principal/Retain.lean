module

public import GIReduce.Vector.Affine.Principal.Even
public import GIReduce.Vector.Affine.Principal.Packet
public import GIReduce.Vector.Affine.Principal.PerfectMap

@[expose] public section

/-!
# Retained alternating factors

A whole perfect layer is retained when its natural degree is large.
The subgroup supplied to the position solver maps onto the full even base.
On this subgroup the kernel commutes with the active layer, so it acts by
scalars because the active algebra has the original field as its center.
-/

namespace GI.Vector.Affine.Payload

open Equiv Subgroup

variable {G : Type} [Group G] {n r : ℕ} (q : G →* Wreath (Perm (Fin n)) (Fin r)) (hn : 5 ≤ n)

def even : Payload G where
  letters := Bundle.rectangle r n hn
  support := (evenBase (Fin r) n).range.comap q
  read := evenRead.comp ((q.comp ((evenBase (Fin r) n).range.comap q).subtype).codRestrict _
    fun g => g.property)

theorem even_hidden : (even q hn).invisible = q.ker := by
  ext g
  rw [hidden,MonoidHom.mem_ker]
  constructor
  · rintro ⟨h,hg⟩
    have e := base_evenRead (I := Fin r) (n := n) ⟨q g,h⟩
    change evenRead (I := Fin r) (n := n) ⟨q g,h⟩ = 1 at hg
    exact e.symm.trans ((congrArg _ hg).trans (map_one _))
  · intro h
    have hm : q g ∈ (evenBase (Fin r) n).range := h ▸ Subgroup.one_mem _
    refine ⟨hm,evenBase_injective _ _ ?_⟩
    exact (base_evenRead ⟨q g,hm⟩).trans (h.trans (map_one _).symm)

theorem even_onto (U : Subgroup G) (h : U.map q = (evenBase (Fin r) n).range) :
    (even q hn).Realizes U := by
  intro a
  have ha : evenBase (Fin r) n a ∈ U.map q := h.ge ⟨_,rfl⟩
  obtain ⟨g,hg,e⟩ := ha
  have hm : q g ∈ (evenBase (Fin r) n).range := ⟨_,e.symm⟩
  refine ⟨g,hg,hm,evenBase_injective _ _ ?_⟩
  exact (base_evenRead ⟨q g,hm⟩).trans e

end GI.Vector.Affine.Payload

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace PerfectLayer

open Subgroup

variable {K : N.NormalNode} (u : N.PerfectLayer K)

variable [DecidableEq P] (i : u.Index) (t : u.w.Natural i)

omit [DecidableEq P] in
theorem scalar_center : u.U ⊓ (N.action.layerAction u.U).ker ≤ N.Scalars := by
  intro g hg
  apply (N.scalar_iff _).mpr
  have hc : N.action.layerCenter u.U = N.action.intertwiners ⊤ := u.center
  rw [← hc]
  refine (N.action.layer_center_iff _ _).mpr ⟨N.action.layer_mem hg.1,?_⟩
  exact N.action.centralizes_layer _ _
    (fun T ht => ((N.action.intertwines_iff _ _).mp ht g (Subgroup.mem_top _)).symm)
    (fun k hk => ((N.action.layerAction_ker _ _).mp hg.2 k hk).symm)

def keep : N.Packet K where
  chosen := u.w.upper
  below := u.below
  data := Payload.even (u.w.coordinates i t.letters) (by have := t.large; omega)
  inside := Subgroup.map_le_iff_le_comap.mp (u.w.even_image i t).le
  onto := Payload.even_onto _ _ _ (u.w.even_image i t)
  detects := by
    erw [Payload.even_hidden]
    erw [u.kernel i t.letters t.letters_injective]
    exact u.scalar_center
  trivial := by
    erw [Payload.even_hidden]
    erw [u.kernel i t.letters t.letters_injective]
    exact Packet.below_central (L := u.w.upper) (K := K) u.below

end PerfectLayer
end GI.Vector.Affine.Frame
