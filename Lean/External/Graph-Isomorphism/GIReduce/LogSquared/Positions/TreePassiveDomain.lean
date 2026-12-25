module

public import GIReduce.LogSquared.Positions.TreePassiveImage

@[expose] public section

/-!
# A faithful disjoint union for the retained labels and the passive permutation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service
variable {I : Type} (T : I → Type) [∀ i, Group (T i)] (Y : Type)

abbrev Full := (∀ i, T i) × Equiv.Perm Y
abbrev Points := (Σ i, T i) ⊕ Y

def regularPart : RightAction (Full T Y) (Σ i, T i) where
  act x g := ⟨x.1,x.2*g.1 x.1⟩
  act_one x := by change (⟨x.1,x.2*1⟩ : Σ i, T i) = x; rw [mul_one]
  act_mul x g h := by
    change (⟨x.1,x.2*(g.1 x.1*h.1 x.1)⟩ : Σ i, T i) = ⟨x.1,(x.2*g.1 x.1)*h.1 x.1⟩
    rw [mul_assoc]

def onPoints : RightAction (Full T Y) (Points T Y) :=
  (regularPart T Y).sum (RightAction.ofPerm (MonoidHom.snd _ _))

theorem detects : Function.Injective (onPoints T Y).toPerm := by
  intro x y h
  apply Prod.ext
  · funext i
    have he := DFunLike.congr_fun (congrArg Inv.inv h) (Sum.inl ⟨i,1⟩)
    rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply] at he
    have hh : (⟨i,1*x.1 i⟩ : Σ i, T i) = ⟨i,1*y.1 i⟩ := Sum.inl.inj he
    simpa using hh
  · ext z
    exact Sum.inr.inj (DFunLike.congr_fun h (Sum.inr z))

variable [Fintype I] [∀ i, Fintype (T i)] [Fintype Y]

def domain : Domain (Full T Y) (Points T Y) :=
  ⟨onPoints T Y,detects T Y,Finset.univ.toList,by simp,Finset.nodup_toList _⟩

omit [∀ i, Group (T i)] in
theorem points_count : Fintype.card (Points T Y) =
    (∑ i, Fintype.card (T i)) + Fintype.card Y := by
  simp only [Points,Fintype.card_sum,Fintype.card_sigma]

end Passive

end Mixed
end GI.LogSquared.Positions
end

