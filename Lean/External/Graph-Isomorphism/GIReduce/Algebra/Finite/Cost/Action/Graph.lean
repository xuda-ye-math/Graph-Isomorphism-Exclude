module

public import GITheory.Group.Maps.Actions
public import GIReduce.Algebra.Finite.Cost.Permutation.Membership

@[expose] public section

/-!
# Evaluating action images from generator data

Sift only on the source permutation domain, keeping a target
component on every representative. The graph of a homomorphism
has the same base as its source. No action on the target and no
enumeration of target group elements are needed.
-/

namespace GI.FiniteAlgebra.ActionProgram

open PermutationProgram

variable {G H X : Type*} [Group G] [Group H] (ρ : RightAction G X) (xs : List X)
    (hf : Function.Injective ρ.toPerm) (hx : ∀ x, x ∈ xs)
    (s : List G) (f : G →* H)

def graph (s : List G) (f : G →* H) : List (G × H) := s.map fun g => (g,f g)

theorem mem_graph (z : G × H) :
    z ∈ listGroup (graph s f) ↔ z.1 ∈ listGroup s ∧ z.2 = f z.1 := by
  change z ∈ listGroup (s.map ((MonoidHom.id G).prod f)) ↔ _
  rw [listGroup_map,Subgroup.mem_map]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨hg,rfl⟩
  · rintro ⟨h,e⟩
    exact ⟨z.1,h,Prod.ext rfl e.symm⟩

abbrev sourceAction (H : Type*) [Group H] : RightAction (G × H) X := ρ.comap (MonoidHom.fst G H)

include hf hx in
theorem base : Sift.IsBase (sourceAction ρ H) (xs ++ []) (listGroup (graph s f)) := by
  intro z hz he
  have h₁ : z.1 = 1 := ρ.eq_of_act_eq hf fun x =>
    (he x (List.mem_append_left _ (hx x))).trans (ρ.act_one x).symm
  have h₂ := ((mem_graph s f z).mp hz).2
  rw [h₁,map_one] at h₂
  exact Prod.ext h₁ h₂

variable [Fintype X] [DecidableEq X]

def value (pairs : List (G × H)) (g : G) : H :=
  (Sift.recover (sourceAction ρ H) xs [] pairs (g,1)).2

include hf hx in
theorem value_eq (g : G) (hg : g ∈ listGroup s) :
    value ρ xs (graph s f) g = f g := by
  have hb := base ρ xs hf hx s f
  let z := Sift.recover (sourceAction ρ H) xs [] (graph s f) (g,1)
  have hz : z ∈ listGroup (graph s f) := Sift.recover_mem _ _ _ hb _
  have hi := (mem_graph s f (g,f g)).mpr ⟨hg,rfl⟩
  have h₁ : z.1 = g := ρ.eq_of_act_eq hf fun x =>
    Sift.recover_agrees (g := (g,1)) _ _ _ hb hi (fun _ _ => rfl) x (hx x)
  exact ((mem_graph s f z).mp hz).2.trans (congrArg f h₁)

def evaluate (xs : List X) (pairs : List (G × H)) (g : G) : Plan (G × H) X H :=
  (recover xs [] pairs (g,1)).bind fun z => .done z.2

variable [DecidableEq G] [DecidableEq H]

include hf hx in
theorem evaluate_spec {b a : ℕ} (hb : xs.length ≤ b) (ha : s.length ≤ a)
    (g : G) (hg : g ∈ listGroup s) :
    Computes (sourceAction ρ H) (evaluate xs (graph s f) g) (f g)
      (recoverUnits (Fintype.card X) b a) := by
  rw [← value_eq ρ xs hf hx s f g hg]
  exact (recover_spec (sourceAction ρ H) xs [] hb (graph s f)
    ((List.length_map ..).le.trans ha) (g,1)).thenRet Prod.snd

end GI.FiniteAlgebra.ActionProgram
