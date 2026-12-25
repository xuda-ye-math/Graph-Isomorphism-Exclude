module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.SimpleSlots
public import GITheory.Vector.Source.Atoms.Partition

@[expose] public section

/-!
# Ordered quadruples and the large-slot test

A label stabilizer preserves the union of the four subsets by the
actual slot bijection. The fixed-slot test applies to the inverse
bijection as well, which is the local permutation homomorphism in
the conjugation convention.
-/

noncomputable section

namespace GI.Vector.Coordinates.SimpleSlots

open GI.Vector.Source.Atoms Module

variable {F G X : Type} [Field F] [Group G] {V : X → Type}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
    {M : TensorMotion F V G} (S : SimpleSlots M)

abbrev Label := ∀ i, Fin 4 → (S.pieces i).I

def labels : RightAction G S.Label where
  act a g i k := S.move g i (a (M.π g i) k)
  act_one a := funext fun i => funext fun k => S.move_one i (fun j => a j k)
  act_mul a g h := funext fun i => funext fun k => S.move_mul g h i (fun j => a j k)

variable (a : S.Label)

def B (i : X) (hi : S.C i) (k : Fin 4) : Finset (S.slot i hi).Ω :=
  ((S.optional i).read hi (a i k)).val

theorem retained (i : X) (hi : S.C i) (k : Fin 4) :
    2 ^ (S.B a i hi k).card ≤ finrank F (V i) ^ 32 :=
  (S.slot i hi).retained _

theorem four_carry (g : G) (i : X) (v : GI.Vector.Affine.Frame.FourthPower.Space F (V (M.π g i)))
    (hv : (S.pieces _).four.q (a (M.π g i)) v = 0) :
    (S.pieces i).four.q (S.labels.act a g i) (fourth F (M.lift g i) v) = 0 :=
  (S.pieces _).four_carry (S.pieces i) (M.lift g i) (a _) (S.labels.act a g i)
    (fun k => S.carry g i (a _ k)) v hv

variable {g : G} (hg : S.labels.act a g = a)

include hg in
theorem moves_B (i j : X) (h : M.π g i = j) (hi : S.C i) (hj : S.C j) (k : Fin 4) :
    (S.B a j hj k).map (S.e g i j h hi hj).toEmbedding = S.B a i hi k := by
  have he := S.move_data g i j h hi hj (fun x => a x k)
  have he' : S.move g i (a (M.π g i) k) = a i k := congrFun (congrFun hg i) k
  rw [he'] at he
  exact he.symm

include hg in
theorem moves_letters (i : X) (hi : S.C i) :
    (letters (S.B a (M.π g i) (S.source g i hi))).map
      (S.e g i _ rfl hi (S.source g i hi)).toEmbedding = letters (S.B a i hi) := by
  ext x
  simp only [letters,Finset.mem_map_equiv,Finset.mem_biUnion]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [← Finset.mem_map_equiv,S.moves_B a hg]

include hg in
theorem stable_size (i : X) (t : ℕ) :
    (∃ h : S.C (M.π g i), t + 2 < 2 ^ (letters (S.B a (M.π g i) h)).card) ↔
      (∃ h : S.C i, t + 2 < 2 ^ (letters (S.B a i h)).card) := by
  have he (hi : S.C i) : (letters (S.B a (M.π g i) (S.source g i hi))).card =
      (letters (S.B a i hi)).card := by
    rw [← S.moves_letters a hg i hi,Finset.card_map]
  constructor
  · rintro ⟨hj,hw⟩
    have hi := (S.stable g i).mp hj
    exact ⟨hi,by rw [← he hi]; exact hw⟩
  rintro ⟨hi,hw⟩
  exact ⟨S.source g i hi,by rw [he]; exact hw⟩

include hg in
theorem preserve (i : X) (hi : S.C i) (h : M.π g i = i) (k : Fin 4)
    (x : (S.slot i hi).Ω) :
    (S.e g i i h hi hi).symm x ∈ S.B a i hi k ↔ x ∈ S.B a i hi k := by
  rw [← Finset.mem_map_equiv,S.moves_B a hg]

end GI.Vector.Coordinates.SimpleSlots
