module

public import GIE.Closure.Equivariance

@[expose] public section

/-! # Only colors that occur on one of the two sides must be tested -/

noncomputable section
namespace GIE.Closure

open Equiv

variable {V W C D : Type}

variable {P : Relation V} {L : V → V → D}

def mass (P : Relation V) (L : V → V → D) (x y : V) (d : D) :=
  amount (fun z => P y z ∧ L x z = d)

theorem histogram [Finite V] (h : Equivalence P) (x y : V) :
    balanced L P x y ↔ ∀ a b, mass P L x b (L a b) = mass P L y b (L a b) := by
  constructor
  · rintro ⟨e,p⟩ a b
    apply through e
    intro z
    exact and_congr ⟨fun u => h.trans u (p z).1,fun u => h.trans u (h.symm (p z).1)⟩
      (by rw [(p z).2])
  · intro k
    let F := fun v z => (P z,L v z)
    have t : Aligned (F x) (F y) := by
      apply scan.mpr
      intro c hc
      have aux (v b : V) :
          amount (fun z => F x z = F v b) = amount (fun z => F y z = F v b) := by
        have r (i : V) : P i = P b ↔ P b i := (same h).trans ⟨h.symm,h.symm⟩
        simpa only [F,Prod.mk.injEq,r,mass] using k v b
      rcases hc with ⟨b,rfl⟩ | ⟨b,rfl⟩
      · exact aux x b
      · exact aux y b
    obtain ⟨e,p⟩ := t
    exact ⟨e,fun z => ⟨(same h).mp (congrArg Prod.fst (p z)),congrArg Prod.snd (p z)⟩⟩

theorem aligned_colors [Finite V] (h : Equivalence P) (x y : V) :
    balanced L P x y ↔ ∀ b d, mass P L x b d = mass P L y b d := by
  constructor
  · rintro ⟨e,p⟩ b d
    apply through e
    intro z
    exact and_congr ⟨fun u => h.trans u (p z).1,fun u => h.trans u (h.symm (p z).1)⟩
      (by rw [(p z).2])
  · exact fun f => (histogram h x y).mpr fun _ b => f b _

end GIE.Closure
