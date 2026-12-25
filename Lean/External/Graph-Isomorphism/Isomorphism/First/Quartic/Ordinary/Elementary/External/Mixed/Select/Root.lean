module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Loop

@[expose] public section

/-!
# The selection call at a relaxed mixed answer

The initial group consists of the generators of the relaxed answer.
They are used in their input order, with membership proofs attached.
The final permutation words are on the original two blocks.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open GI.Position.Batches.Mixed (Node)

universe w r s

section

variable {G P : Type} {ι : Type r} {F : Type s} [Group G] [DecidableEq ι] [Field F]
    [Fintype P] [DecidableEq P] [DecidableEq G] [Finite G] {k b : ℕ}
    (N : Node.{w} G ι P F k) (v : P ≃ Fin b) (z : GeneratorCoset N.L)

local instance : DecidableEq N.L := N.R.actualEq

def root : Scene where
  S := listGroup z.generators
  G := G
  X := N.X
  P := P
  w := Family.positionMap N.A.action N.η (listGroup z.generators).subtype
  faithful := N.A.ambient.subtype_injective.comp
    (N.R.injective.comp (listGroup z.generators).subtype_injective)
  d := N.R.positionsDomain
  R := N.branchDomain z
  b := b
  v := v
  t := k
  local_bound i := (Family.local_bound N.η _ i).trans (N.R.local_order i)

def first : Pass := ⟨root N v z,internal z.generators⟩

theorem root_act :
    (root N v z).u = (actual N.R v).comp (listGroup z.generators).subtype := by
  change cover N.R.positionsDomain
    ((N.R.domain.restrict N.η N.R.injective).restrict _ (listGroup z.generators).subtype_injective) v = _
  rw [cover_restrict,actual_eq]

theorem first_gens :
    (first N v z).s.map (first N v z).a.u = z.generators.map (actual N.R v) := by
  change (internal z.generators).map (root N v z).u = _
  rw [root_act]
  exact internal_numbered _ _

theorem output (ht : 0 < k) (hd : N.degree ≤ 2^k) :
    let x := first N v z
    (x.a.R.solution x.a.faithful x.a.d.points x.a.d.full x.a.local_bound x.s).map x.a.u =
      (N.select ht hd z).generators.map ((actual N.R v).comp (listGroup z.generators).subtype) := by
  rw [← root_act]
  rfl

end

variable {α : Type} {Γ : Formula.Context α} {G P : α → Type} {ι : α → Type r} {F : α → Type s}
    [∀ i, Group (G i)] [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    [∀ i, Finite (G i)] [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (ι i)] [∀ i, Field (F i)]
    {k b : α → ℕ} (N : ∀ i, Node.{w} (G i) (ι i) (P i) (F i) (k i))
    (v : ∀ i, P i ≃ Fin (b i))
    (h : Exposed Γ (fun i => (N i).R) v)
    (hc : Num Γ (fun i => 2^k i))
    (ps : Word Γ (fun i => Codec.nat.list.put
      ((N i).R.domain.points.map (fun y => (v i y).val))))
    (z : ∀ i, GeneratorCoset (N i).L)
    (hz : Word Γ (fun i => Pullback.coset (actual (N i).R (v i)) (z i)))

include h hc ps hz

theorem ready :
    Known Γ (fun i => first (N i) (v i) (z i)) := by
  refine ⟨⟨h.count,h.width,cap_num h.count hc h.budget,h.marks,ps⟩,?_⟩
  obtain ⟨hs,_⟩ := Pullback.parts (fun i => actual (N i).R (v i)) z h.degree hz
  exact Word.congr hs (fun i => congrArg (Codec.permutation _).list.put (first_gens _ _ _).symm)

theorem select_of_advances (step : Advances) (ht : ∀ i, 0 < k i) (hd : ∀ i, (N i).degree ≤ 2^k i) :
    PermList Γ (fun i => ((N i).select (ht i) (hd i) (z i)).generators.map
      ((actual (N i).R (v i)).comp (listGroup (z i).generators).subtype)) :=
  Word.congr ((ready N v h hc ps z hz).solution step)
    (fun i => congrArg (Codec.permutation _).list.put (output _ _ _ (ht i) (hd i)))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

