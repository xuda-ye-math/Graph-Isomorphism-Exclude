module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCenterSize
public import GIReduce.LogSquared.Positions.TreePassiveRoundLanding

@[expose] public section

/-!
# Keep central splitting evidence through recognition of the matrix model
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data
open GI.ClassicalGroup GI.Simple.ClassicalBridge Matrix
open scoped MatrixGroups
variable {T F : Type} [Group T] [Field F] [DecidableEq T] [DecidableEq F]
    {u : List T} {hu : ∀ x, x ∈ u} {n : ℕ}

def SplitModel (T F : Type) [Group T] [Field F] (n : ℕ) : Prop :=
  ∃ M : MatrixCover T F n, CentralSections.{0} M.G

theorem split_linear (s : CoverTable SL(n,F)) (hd : Decoded hu s)
    (hc : CentralSections.{0} SL(n,F)) : SplitModel T F n := by
  obtain ⟨e,_⟩ := hd
  obtain ⟨π,hπ,hk⟩ := GI.LogSquared.Models.quotient e
  refine ⟨⟨Fin n,Nat.card_fin _,SL(n,F),s,SpecialLinearGroup.toGL,
    SpecialLinearGroup.toGL_injective,π,hπ,hk,?_⟩,hc⟩
  intro g hg
  rw [hk,Matrix.SpecialLinearGroup.mem_center_iff] at hg
  obtain ⟨c,_,he⟩ := hg
  exact ⟨c,he⟩

theorem split_catalogue {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (GL I F)}
    (s : CoverTable H) (hd : Decoded hu s) (hs : ScalarCenter H)
    (hc : CatalogCover H) (hm : Nat.card I = n) : SplitModel T F n := by
  obtain ⟨e,_⟩ := hd
  obtain ⟨π,hπ,hk⟩ := GI.LogSquared.Models.quotient e
  refine ⟨⟨I,hm,H,s,H.subtype,H.subtype_injective,π,hπ,hk,?_⟩,hc.split⟩
  intro g hg
  rw [hk,← hs] at hg
  obtain ⟨c,he⟩ := (show g.val ∈ scalars I F from hg)
  exact ⟨c.val,congrArg Units.val he⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

