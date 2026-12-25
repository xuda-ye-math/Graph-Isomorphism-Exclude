module

public import GIReduce.Position.Batches.Assembly
public import GIReduce.Position.Batches.Stages
public import GIReduce.Position.Batches.PlaceAll
public import GIReduce.Position.Batches.IntersectRows

@[expose] public section

/-!
# An aligned ordinary branch with the actual complementary group

Recursive mixed-vector questions use the ambient restriction and a
projection from the actual subgroup. All replies are saved before
visiting the eligible batch elements. Only intersections are needed
after this first stage.
-/

namespace GI.Position.Batches.Family

open GI.FiniteAlgebra.Transport WreathAction Coupling BudgetTest

universe v

variable {F H V C L T : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group T]
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X] {w : H →* Wreath G X}
  {D : Context F H V C} {t : ℕ} {d : Cˣ} (A : Family D w t)
  (x y : V) (E : A.Choices x) (η : L →* H) (r : H → L)
  {B B' : Finset X} (ψ : T →* A.Y B) (hb : B ∈ A.batches)
  (xs : List B) (gs : List (A.Eligible x B)) (q : GeneratorCoset L)
  (m₀ : withinBatch w B) (z : A.space x B)

abbrev OrdinaryReply :=
  Stages.Reply (Child.Over (F := F) (V := A.space x B) ψ)
    (Pair.Reply (H := T)) (Pair.Reply (H := H))

def ordinary : Query (A.OrdinaryReply x ψ) (Option (GeneratorCoset L)) :=
  Stages.chain
    ((E B).gatherOver (trim w B) t xs gs (A.source x B) z rfl (A.commutes B hb) ψ)
    (fun a => placeAll (A.Eligible x B).subtype (A.combined ψ) (m₀.val * η q.rep) gs
      ((E B).intersectRows (trim w B) t xs gs (A.source x B) z rfl (A.commutes B hb) ψ a))
    (Coupling.join η r q)

variable (f : ∀ p, A.OrdinaryReply x ψ p)
  [Finite H] (hx : ∀ i, i ∈ xs) (hn : xs.length = Nat.card B)
  (hl : ∀ i, Nat.card (localMap (trim w B) i).range ≤ 2^t)

include hx hn hl in
theorem ordinary_count :
    ((A.ordinary x E η r ψ hb xs gs q m₀ z).requests f).length ≤
      2^charge (Nat.card B) t + (gs.length * ((rows xs t).length - 1) + gs.length) := by
  rw [ordinary,Stages.chain_requests,List.length_append,List.length_map,
    List.length_append,List.length_map,List.length_map]
  refine Nat.add_le_add ((E B).gatherOver_count _ _ _ _ _ _ _ _ _ _ hx hn hl)
    (Nat.add_le_add (placeAll_count _ _ _ _ _ _ _ (fun g _ => ?_)) ?_)
  · exact (E B).intersectRows_count _ _ _ _ _ _ _ _ _ _ g _
  · rw [join_requests,List.length_map,placeAll_run]
    exact byElements_length _ _ _ _ _

variable (hz : (A.space x B).map (D.move (m₀.val * η q.rep) d).toLinearMap = A.space y B')

include hx hn hl in
theorem ordinary_correct (hr : Function.LeftInverse r η) (h : A.Split η ψ q B')
    (hg : ∀ g, g ∈ gs) (hA : A.scheme = .budget)
    {I : Finset B} (hI : I.Nonempty) (ht : I.card ≤ t) :
    answers ((A.ordinary x E η r ψ hb xs gs q m₀ (A.goal x y η q m₀ hz)).run f) =
      q.solutions ∩ A.cell x y E η B B' := by
  have hs : listGroup gs = ⊤ :=
    top_unique (fun g _ => Subgroup.subset_closure (hg g))
  rw [ordinary,Stages.chain_run,placeAll_run]
  apply A.joinElements_correct x y E η r ψ q m₀ hz (Stages.last f) hr hb h gs _ hg
  intro g v
  rw [success,hA]
  exact (E B).intersectRows_iff _ _ _ _ _ _ _ _ _ _ _ (Stages.middle f) hs hx hn hl hI ht v

end GI.Position.Batches.Family
