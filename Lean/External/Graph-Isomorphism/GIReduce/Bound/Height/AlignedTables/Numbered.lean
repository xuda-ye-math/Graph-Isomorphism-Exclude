module

public import GIReduce.Bound.Height.AlignedTables.Independent
public import GIReduce.Bound.Height.Paired.Service

@[expose] public section

/-!
# Numbering and generating the equal-top subgroup

Lift the first generators through the second projection and append
the kernel of that projection. Sifting bounds both lists in the
paired problem by the square of the corresponding faithful degree.
-/

namespace GI.Faithful

open GI.Service Function

variable {G H Q : Type} [Group G] [Group H] [Group Q] {d m l s k n : ℕ}

namespace Numbered

variable (M : Numbered d m G)

def domain : Domain G (Fin m) where
  ρ := RightAction.ofPerm M.action
  faithful := by rw [RightAction.toPerm_ofPerm]; exact M.injective
  points := List.finRange _
  nodup := List.nodup_finRange _
  covers := List.mem_finRange

def reduced : Numbered d m G :=
  letI := M.injective.decidableEq
  { M with
    gens := M.domain.reduce M.gens
    generated := (M.domain.reduce_eq _).trans M.generated }

theorem reduced_bound : M.reduced.gens.length ≤ m^2 := by
  let := M.injective.decidableEq
  simpa only [reduced,Fintype.card_fin] using M.domain.reduce_bound M.gens

def subgroup (D : Subgroup G) (s : List G) (h : listGroup s = D) : Numbered d m D where
  action := M.action.comp D.subtype
  injective := M.injective.comp D.subtype_injective
  gens := fullList _ _ h
  generated := fullList_eq _ _ h
  classBound := M.classBound.subgroup D

def product (N : Numbered d l H) : Numbered d (m+l) (G × H) where
  action := Linked.Presented.Side.productAction M.action N.action
  injective := Linked.Presented.Side.productAction_injective _ _ M.injective N.injective
  gens := productGenerators M.gens N.gens
  generated := by rw [listGroup_product,M.generated,N.generated,Subgroup.top_prod_top]
  classBound := Wreath.product_class M.classBound N.classBound

def lifting (U : Numbered d s Q) (p : G →* Q) :=
  Lifts.compute M.action U.action M.injective U.injective p M.gens

theorem lifted (U : Numbered d s Q) (p : G →* Q) (hp : Surjective p) (q : Q) :
    p ((M.lifting U p).pick q) = q := by
  apply (M.lifting U p).maps
  rw [M.generated,Subgroup.map_top_of_surjective _ hp]
  exact Subgroup.mem_top _

theorem lifting_kernel (U : Numbered d s Q) (p : G →* Q) :
    listGroup (M.lifting U p).kernel = p.ker := by
  rw [(M.lifting U p).kernel_eq,M.generated,top_inf_eq]

end Numbered

namespace Linked.Panel

variable {D : Window Q k n} (P : Panel D G) (R : Panel D H)
    (M : Numbered d m G) (N : Numbered d l H) (U : Numbered d s Q)

def matched := M.gens.map fun g => (g,(N.lifting U R.top).pick (P.top g))

def listPairs := P.matched R M N U ++ productGenerators [] (N.lifting U R.top).kernel

theorem listPairs_eq : listGroup (P.listPairs R M N U) = P.Pairs R := by
  rw [listPairs,listGroup_append,listGroup_product,N.lifting_kernel,
    show listGroup ([] : List G) = ⊥ by simp [listGroup]]
  apply equalPairs_generated _ _ _ _ bot_le
  · intro v hv
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
    exact (N.lifted U R.top R.onto _).symm
  rw [matched,List.map_map]
  change listGroup (M.gens.map id) = ⊤
  rw [List.map_id,M.generated]

def numbering : Numbered d (m+l) (P.Pairs R) :=
  ((M.product N).subgroup _ _ (P.listPairs_eq R M N U)).reduced

def paired : Paired d (m+l) s k n (P.Pairs R) Q where
  system := P.twin R
  cover := (P.numbering R M N U).action
  faithful := (P.numbering R M N U).injective
  generators := (P.numbering R M N U).gens
  generated := (P.numbering R M N U).generated
  numbered := U.reduced
  onto := P.common_onto R
  incidence i p := decide (D.owner p = i) && D.active p
  incidence_eq _ _ := by rw [Bool.and_eq_true,decide_eq_true_eq]; rfl

theorem passes (hp : P.Complete) (hr : R.Complete) :
    (P.paired R M N U).test = true :=
  (P.paired R M N U).test_exact.mpr (P.independent R hp hr)

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame.Stage

theorem displayed {j : Internal d} {F : Frame j} {a : ℕ}
    (ord : Simple.ExceptionalOrder.{0} d a)
    (hm : m+l ≤ 4 * (F.degree + F.markCount true)) (hs : s ≤ F.degree)
    (hk : k ≤ n) (hn : n ≤ F.markCount true)
    (hr : ∀ i, Nat.card {p : Fin n // D.owner p = i} ≤ maxRow F a)
    (ht : Nat.clog 2 (Nat.card Q) ≤ F.topLog) :
    (P.paired R M N U).Displayed F a := by
  refine (P.paired R M N U).displayed ord hm hs hk hn
    (((M.product N).subgroup _ _ (P.listPairs_eq R M N U)).reduced_bound)
    U.reduced_bound (P.numbering R M N U).classBound ?_ ht
  intro i
  exact (Nat.card_le_card_of_injective
    (fun p : (P.twin R).fiber i => (⟨p.val,p.property.1⟩ : {p : Fin n // D.owner p = i}))
    (fun _ _ h => Subtype.ext (congrArg (fun p : {p : Fin n // D.owner p = i} => p.val) h))).trans (hr i)

end Linked.Panel
end GI.Faithful
