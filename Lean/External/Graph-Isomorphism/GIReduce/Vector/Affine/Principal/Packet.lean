module

public import GIReduce.Vector.Affine.Principal.Payload
public import GIReduce.Vector.Affine.Principal.LayerMap

@[expose] public section

/-!
# Preserving the whole alternating image through normal descent

Given a letter projection on the current layer and another on its
centralizer, concatenate their generator lists and compress the result.
The two projections vanish on the other subgroup. Their direct product
is onto and its kernel acts by scalars.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

open Subgroup

structure Packet (N : Frame.{0,0} p P d) (K : N.NormalNode) where
  chosen : N.NormalNode
  below : chosen.group ≤ K.group
  data : Payload N.G
  inside : chosen.group ≤ data.support
  onto : data.Realizes chosen.group
  detects : chosen.group ⊓ data.invisible ≤ N.Scalars
  trivial : (N.action.layerAction K.group).ker ≤ data.invisible

namespace Packet

variable {K L : N.NormalNode} (A : N.Packet K) (B : N.Packet L)

def empty (K : N.NormalNode) (U : N.NormalNode) (hle : U.group ≤ K.group)
    (hc : U.group ≤ N.Scalars) : N.Packet K where
  chosen := U
  below := hle
  data := ⟨Bundle.empty,⊤,1⟩
  inside := le_top
  onto _ := ⟨1,U.group.one_mem,Subgroup.mem_top _,funext fun i => Fin.elim0 i⟩
  detects := inf_le_left.trans hc
  trivial _ _ := ⟨⟨_,Subgroup.mem_top _⟩,rfl,rfl⟩

def finish (K : N.NormalNode) (hc : K.group ≤ N.Scalars) :=
  empty K K le_rfl hc

def skip (K : N.NormalNode) :=
  empty K (Search.Node.bot _ _) bot_le bot_le

theorem below_central (hle : L.group ≤ K.group) :
    (N.action.layerAction K.group).ker ≤ (N.action.layerAction L.group).ker := by
  intro g hg
  exact (N.action.layerAction_ker _ _).mpr (fun k hk =>
    (N.action.layerAction_ker _ _).mp hg k (hle hk))

variable [DecidableEq P]

def append (hle : L.group ≤ K.group)
    (hA : A.chosen.group ≤ (N.action.layerAction L.group).ker)
    (hB : L.group ≤ A.data.invisible) : N.Packet K := by
  have ha : A.chosen.group ≤ B.data.invisible := hA.trans B.trivial
  have hb : B.chosen.group ≤ A.data.invisible := B.below.trans hB
  refine {
    chosen := A.chosen.join N.domain B.chosen
    below := sup_le A.below (B.below.trans hle)
    data := A.data.sum B.data
    inside := sup_le (le_inf A.inside (ha.trans B.data.support_le))
      (le_inf (hb.trans A.data.support_le) B.inside)
    onto := A.data.sum_realizes _ A.onto B.onto ha hb
    detects := ?_
    trivial := ?_ }
  · intro x hx
    obtain ⟨a,h₁,b,h₂,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
      (show x ∈ A.chosen.group ⊔ B.chosen.group from hx.1)
    have h := (A.data.sum_invisible B.data).le hx.2
    exact N.Scalars.mul_mem (A.detects ⟨h₁,(A.data.invisible.mul_mem_cancel_right (hb h₂)).mp h.1⟩)
      (B.detects ⟨h₂,(B.data.invisible.mul_mem_cancel_left (ha h₁)).mp h.2⟩)
  · rw [Payload.sum_invisible]
    exact le_inf A.trivial ((below_central hle).trans B.trivial)

def cover : N.LetterCover where
  gens := A.chosen.gens
  count := A.data.letters.count
  colors := A.data.letters.colors
  letters := A.data.letters.letters
  project := A.data.letters.present.toMonoidHom.comp
    (A.data.read.comp (Subgroup.inclusion (A.chosen.generated.le.trans A.inside)))
  onto x := by
    obtain ⟨g,hg,hs,he⟩ := A.onto (A.data.letters.present.symm x)
    refine ⟨⟨g,A.chosen.generated.ge hg⟩,?_⟩
    exact (congrArg A.data.letters.present he).trans (A.data.letters.present.apply_symm_apply _)
  kernel g hg := by
    have h : A.data.read ⟨g.val,A.inside (A.chosen.generated.le g.property)⟩ = 1 :=
      A.data.letters.present.injective (hg.trans (map_one _).symm)
    exact (N.action.adjoint.left_eq_one _).mp
      (A.detects ⟨A.chosen.generated.le g.property,A.data.hidden.mpr ⟨_,h⟩⟩)

end Packet
end GI.Vector.Affine.Frame
