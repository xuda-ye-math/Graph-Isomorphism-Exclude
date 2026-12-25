module

public import GIReduce.LogSquared.Coordinates.BlockChart

@[expose] public section

/-! # Read the retained chart from the outcome at the orbit representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine GI.Vector.Source Equiv
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

structure ChartPick (T : Type) [Group T] (w l p : ℕ) (letter : Prop) where
  chart : LinearChart T w
  heavy : l ≤ w → CharP chart.F p
  trivial : letter → Subsingleton chart.G

def tinyPick {T : Type} [Group T] {w l k : ℕ} {letter : Prop}
    (hs : Subsingleton T) (hw : w = 1) (hl : 1 < l) : ChartPick T w l k letter :=
  let _ : DecidableEq T := fun a b => isTrue (hs.elim a b)
  let s : CoverTable T := ⟨[1],fun _ => List.mem_singleton.mpr (hs.elim _ _),by simp⟩
  ⟨LinearChart.binary s (1 : T →* Perm (Fin 1)) (fun _ _ _ => hs.elim _ _)
    ((Nat.card_fin _).trans hw.symm),fun h => (hl.not_ge (hw ▸ h)).elim,fun _ => hs⟩

open GI.Simple GI.LogSquared.Classical.Twist.Data
def retainedPick (i : C.activeSlots) (hi : keptAt C i c main O)
    (he : O.embed (O.kind i) = i) :
    ChartPick (restriction C i O) (weightAt C i O) (Cutoff.threshold N.action.weight) p False := by
  cases ho : outcome C (O.embed (O.kind i)) with
  | none =>
    have hz : restriction C i O = ⊥ := by unfold restriction; rw [ho]
    apply tinyPick _ _ (Row.one_light _)
    · rw [hz]; infer_instance
    · unfold weightAt; rw [ho]
  | some a =>
    let j := O.embed (O.kind i)
    let _ := C.factorEq j
    have hp : a.1.val.p = p := by
      rcases classify C i c main O hi.1 hi.2 with ⟨hz,_⟩ | ⟨b,hb,hb',_⟩
      · simp [ho] at hz
      · exact (Option.some.inj (hb.symm.trans ho)) ▸ hb'
    have hr : Ready (table C j).all a := outcome_some C j c main ho
    have hw : weightAt C i O = a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) := by
      unfold weightAt; rw [ho]
    let D : NaturalCover (C.movingType i) p (weightAt C i O) :=
      cast (congrArg₂ (fun x t => NaturalCover (C.movingType x) t (weightAt C i O)) he hp)
        (cast (congrArg (NaturalCover (C.movingType j) a.1.val.p) hw.symm) hr.readCover)
    have hl : restriction C i O = LocalBudget.inners _ (C.movingAut_full i) := by
      unfold restriction; rw [ho]
    let f := toInner (MonoidHom.id (C.movingType i)) (C.movingAut_full i)
    have hf : Function.Injective f := fun _ _ h => GI.Simple.conj_injective (congrArg Subtype.val h)
    let e := (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hl.symm)
    exact ⟨(LinearChart.natural D).rename e,fun _ => D.characteristic,False.elim⟩

end GI.LogSquared.Coordinates.Native
end
