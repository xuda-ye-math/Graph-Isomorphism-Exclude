module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Entries

@[expose] public section

/-!
# Listing the product basis deterministically

Insert the choices for one slot at a time in the supplied order.
There is precisely one empty multi-index. No ordering of a finite
function space is needed.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

variable {X : Type} [DecidableEq X] (n : X → ℕ) [∀ i, NeZero (n i)]

def indices : List X → List (∀ i, Fin (n i))
  | [] => [fun _ => 0]
  | i :: xs => ((List.finRange (n i)) ×ˢ indices xs).map
      (fun p => Function.update p.2 i p.1)

theorem indices_mem (xs : List X) (f : ∀ i, Fin (n i)) (hf : ∀ i, i ∉ xs → f i = 0) :
    f ∈ indices n xs := by
  induction xs generalizing f with
  | nil =>
    have he : f = (fun i => (0 : Fin (n i))) := funext fun i => hf i (List.not_mem_nil)
    rw [indices,he,List.mem_singleton]
  | cons i xs ih =>
    let g := Function.update f i 0
    have hg : ∀ j, j ∉ xs → g j = 0 := by
      intro j hj
      by_cases h : j = i
      · subst j
        exact Function.update_self ..
      rw [show g j = f j from Function.update_of_ne h _ _]
      exact hf j (by rw [List.mem_cons]; exact not_or.mpr ⟨h,hj⟩)
    rw [indices]
    exact List.mem_map.mpr ⟨(f i,g),List.mem_product.mpr ⟨List.mem_finRange _,ih g hg⟩,
      by dsimp only [g]; rw [Function.update_idem,Function.update_eq_self]⟩

theorem indices_length (xs : List X) (h : xs.Nodup) :
    (indices n xs).length = ∏ i ∈ xs.toFinset, n i := by
  induction xs with
  | nil => simp [indices]
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp h
    rw [indices,List.length_map,List.length_product,List.length_finRange,ih hn,
      List.toFinset_cons,Finset.prod_insert (by simpa using hi)]

theorem indices_listing [Fintype X] {xs : List X} (h : Listing xs) :
    Listing (indices n xs) := by
  have hf (f) : f ∈ indices n xs := indices_mem n xs f fun i hi => (hi (h.full i)).elim
  refine ⟨List.nodup_iff_length_dedup_eq.mpr ?_,hf⟩
  have he : (indices n xs).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun f => List.mem_toFinset.mpr (hf f)
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup,he,Finset.card_univ,
    Fintype.card_pi,indices_length n xs h.nodup,h.univ]
  simp only [Fintype.card_fin]

def numbered {F : Type} (xs : List X) (m : ℕ)
    (unit : ∀ i, Fin (n i) → Fin (n i) → Fin m → Fin m → F) :
    Input F X (Fin m) (fun i => Fin (n i)) where
  slots := xs
  rows := List.finRange m
  columns := indices n xs
  anchor _ := 0
  unit := unit

theorem numbered_valid {F U G : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]
    {ρ : GI.FiniteAlgebra.LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : System ρ π (fun i => Fin (n i) → F)) {m : ℕ} (a : Module.Basis (Fin m) F U)
    [Fintype X] {xs : List X} (h : Listing xs)
    (unit : ∀ i, Fin (n i) → Fin (n i) → Fin m → Fin m → F)
    (hu : ∀ i j k r c, unit i j k r c = a.repr
      (S.f i (Units.matrix (Pi.basisFun F (Fin (n i))) j k) (a c)) r) :
    (numbered n xs m unit).Valid S a (fun i => Pi.basisFun F (Fin (n i))) :=
  ⟨⟨List.nodup_finRange _,List.mem_finRange⟩,h,indices_listing n h,hu⟩

end GI.Vector.Coordinates.Decompose.Effective
