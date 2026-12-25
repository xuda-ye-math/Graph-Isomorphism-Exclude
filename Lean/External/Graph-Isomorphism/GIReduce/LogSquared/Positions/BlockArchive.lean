module

public import GIReduce.LogSquared.Positions.BlockPrice
public import GIReduce.Query.Saved

@[expose] public section

/-!
# A table of restored cosets from exactly one cyclic query per scheduled key
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F H I : Type} [Field F] [Group H] (D : Centers F H I)
    [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] (s : List H)
variable (P : Shape I)
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (l : List I) {L X : Type} [Group L] (π : L →* H) (τ : H → L)
    (ρ : RightAction L X) (x y : I → X)

variable (hs : ∀ g, g ∈ s) (hl : ∀ i, i ∈ l)


open Coupling
variable (hp : Parameters D P π ρ x y) (ks : List L)
    (hk : listGroup ks = π.ker) (hτ : Function.RightInverse τ π)
    (f : ∀ q : Pair L, q.Reply)

variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq L] (U : GI.Service.Domain L Y)

variable (a : ∀ q, Site D s P l π τ ρ x y q)

abbrev SiteReply (q : Key D s P l) := Stack.Reply (a q).problem.request

def storeReply (q : Key D s P l) (r : SiteReply D s P l π τ ρ x y a q) :=
  Dispatch.Result.shift (upstairs D q.val.1 π).subtype (τ q.val.2.2) r.answer

abbrev Archive := Query.Saved (storeReply D s P l π τ ρ x y a) id (calls D s P l).attach

def contents (r : Archive D s P l π τ ρ x y a) : Table I H L :=
  r.data.map fun z => (z.1.val,z.2)

omit [DecidableEq L] in
include hτ in
theorem archive_exact [Finite L] (r : Archive D s P l π τ ρ x y a) :
    Exact D s P l π ρ x y (contents D s P l π τ ρ x y a r) := by
  constructor
  · rw [contents,List.map_map]
    change r.data.map (Subtype.val ∘ Prod.fst) = _
    rw [← List.map_map,r.keys,List.attach_map_subtype_val]
  · intro z hz
    obtain ⟨⟨q,out⟩,hq,rfl⟩ := List.mem_map.mp hz
    obtain ⟨v,hv⟩ := r.valid _ hq
    change storeReply D s P l π τ ρ x y a q v = out at hv
    rw [← hv]
    let t := restore D _ _ π τ ρ x y hτ _ (rep_hits D _ _ _ _
      ((calls_iff D s P l _ _ _).mp q.property).2.2.2)
      ⟨v.answer,v.sound.trans (site_exact D s P l π τ ρ x y a q),v.short⟩
    exact ⟨t.sound,t.short⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

