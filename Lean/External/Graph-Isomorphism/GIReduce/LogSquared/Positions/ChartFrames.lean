module

public import GIReduce.LogSquared.Positions.ChartDomain
public import GITheory.LogSquared.Positions.Support

@[expose] public section

/-!
# Enumerating the two frame alphabets using the listed coordinate basis
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

abbrev heavyVectors (x : Heavy A w u) : Fintype ((heavy D η fixedNames).V x) :=
  inferInstanceAs (Fintype (space D (A.color x.val)))

abbrev vectorEq (x : Heavy A w u) : DecidableEq ((heavy D η fixedNames).V x) :=
  inferInstanceAs (DecidableEq (space D (A.color x.val)))

def dual (x : Heavy A w u) :
    (heavy D η fixedNames).V x ≃ (heavy D η fixedNames).covectors x :=
  (Pi.basisFun (D.chart (A.color x.val)).F (D.chart (A.color x.val)).I).toDualEquiv.toEquiv

attribute [local instance] vectorEq heavyVectors

abbrev forms (x : Heavy A w u) : Fintype ((heavy D η fixedNames).covectors x) :=
  Fintype.ofEquiv _ (dual D η fixedNames x)

abbrev formEq (x : Heavy A w u) : DecidableEq ((heavy D η fixedNames).covectors x) :=
  (dual D η fixedNames x).symm.injective.decidableEq

attribute [local instance] formEq forms

open GI.LogSquared.Models

def together {I : Type} {V : I → Type} (l : List I) (hl : ∀ i, i ∈ l)
    (hn : l.Nodup) (t : ∀ i, CoverTable (V i)) : CoverTable (Σ i, V i) where
  rows := l.flatMap fun i => (t i).rows.map (Sigma.mk i)
  all x := List.mem_flatMap.mpr ⟨x.1,hl x.1,List.mem_map.mpr ⟨x.2,(t x.1).all x.2,rfl⟩⟩
  unique := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_,hn.imp ?_⟩
    · exact (t i).unique.map (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
    · intro i j h z hz hw
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨w,_,e⟩ := List.mem_map.mp hw
      exact h (congrArg Sigma.fst e.symm)

def alphabet (i : Heavy A w u) : CoverTable ((heavy D η fixedNames).V i) :=
  (D.chart (A.color i.val)).vectors

def dualAlphabet (i : Heavy A w u) : CoverTable ((heavy D η fixedNames).covectors i) where
  rows := (alphabet D η fixedNames i).rows.map (dual D η fixedNames i)
  all v := by
    obtain ⟨x,rfl⟩ := (dual D η fixedNames i).surjective v
    exact List.mem_map_of_mem ((alphabet D η fixedNames i).all x)
  unique := (alphabet D η fixedNames i).unique.map (dual D η fixedNames i).injective

def frameVectors : CoverTable (heavy D η fixedNames).Vectors :=
  together (heavyOrder D) (suborder_full D _) (suborder_distinct D _) (alphabet D η fixedNames)

def frameForms : CoverTable (heavy D η fixedNames).Forms :=
  together (heavyOrder D) (suborder_full D _) (suborder_distinct D _) (dualAlphabet D η fixedNames)

def roster : (heavy D η fixedNames).Catalogue where
  vectors := (frameVectors D η fixedNames).rows
  forms := (frameForms D η fixedNames).rows
  listed := (frameVectors D η fixedNames).all
  full := (frameForms D η fixedNames).all
  vectors_le := (frameVectors D η fixedNames).length.le
  forms_le := (frameForms D η fixedNames).length.le

theorem count {r : ℕ} (h : LinearLayout A w u r p) :
    (schedule (heavy D η fixedNames) (lightOrder D) (roster D η fixedNames) r (level u)).length ≤
      2^(u + 12*r^2) := by
  have hn : Fintype.card (Heavy A w u) ≤ 2^r :=
    (Fintype.card_subtype_le _).trans (h.slots.trans ((Nat.le_add_right u 2).trans
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) h.cutoff))))
  refine (schedule_size _ _ _ _ h.width (width D η fixedNames h) hn).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right ?_ _))
  rw [lightOrder,suborder_length]
  exact card_light h.slots

end Chart

end Mixed
end GI.LogSquared.Positions
end


