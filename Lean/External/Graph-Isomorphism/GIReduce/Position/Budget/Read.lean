module

public import GIReduce.Position.Budget.Plan

@[expose] public section

/-!
# Exact interpretation of the saved recursive answers

Reading a target row only requires recognizing the left coset of the
proposed batch element. The same record can serve every source row.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction

universe u v
variable {F V C : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (xs : List X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M)

def Serves {T : Type*} [Group T] (L : List (Record X (D.batchGroup M U) T)) (r : Row X)
    (g : D.batchGroup M U) (v : T) : Prop :=
  ∃ a q, ((r,a),q) ∈ L ∧ a⁻¹*g ∈ kernel (D.batchMap U w) r ∧ v ∈ answers q

def Meets (L : List (Record X (D.batchGroup M U) Y)) (g : D.batchGroup M U) (v : Y) : Prop :=
  ∀ r ∈ rows xs t, Serves w L r g v

variable (service : ∀ q : Child F Y U, q.Reply)
    [Finite M] [Finite X] (hs : listGroup s = ⊤) (hn : xs.length = Nat.card X)
    (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)

omit [Finite X] in
theorem batch_finite : Finite (D.batchGroup M U) :=
  Finite.of_injective _ (Subgroup.inclusion_injective
    (show D.batchGroup M U ≤ M from inf_le_left))

include hs hn hl in
theorem serves_saved (a : E.Archive w t xs s x y hu hc) (r : Row X) (hr : r ∈ rows xs t) (g : D.batchGroup M U) (v : Y) :
    Serves w a.data r g v ↔
      E.passes x y g v.val (E.testAlgebra (kernel (D.batchMap U w) r)) := by
  let : Finite (D.batchGroup M U) := batch_finite
  constructor
  · rintro ⟨b,q,hq,ha,hv⟩
    obtain ⟨z,hz⟩ := a.valid _ hq
    change (E.issue w x y hu hc (r,b)).Reply at z
    change z.answer = q at hz
    rw [← hz,z.sound,issue_iff] at hv
    exact (E.passes_coset x y v.val ha).mpr hv
  · intro hp
    obtain ⟨b,ha,hg⟩ := covers (D.batchMap U w) xs t s hn
      (fun i => (restricted_image w i).trans (hl i)) hs hr g
    obtain ⟨z,hz⟩ := a.get ha
    refine ⟨b,_,hz,hg,?_⟩
    rw [z.sound,issue_iff]
    exact (E.passes_coset x y v.val hg).mp hp

include hs hn hl in
theorem serves_iff (r : Row X) (hr : r ∈ rows xs t) (g : D.batchGroup M U) (v : Y) :
    Serves w ((E.prepare w t xs s x y hu hc).run service) r g v ↔
      E.passes x y g v.val (E.testAlgebra (kernel (D.batchMap U w) r)) := by
  rw [prepare,Query.run_bind,Query.run]
  exact E.serves_saved w t xs s x y hu hc hs hn hl _ r hr g v

include hs hn hl in
theorem meets_iff (hx : ∀ i, i ∈ xs) {I : Finset X} (hI : I.Nonempty) (ht : I.card ≤ t)
    (g : D.batchGroup M U) (v : Y) :
    Meets w t xs ((E.prepare w t xs s x y hu hc).run service) g v ↔
      E.passes x y g v.val (E.extraFor w t .budget) := by
  rw [E.recombine x y g v.val hu hc _ (tests_nonempty w .budget hI ht)
    _ (E.mem_extraFor w t .budget)]
  constructor
  · intro h L hL
    obtain ⟨r,hr,rfl⟩ := (budget_list w t xs hx hn L).mp hL
    exact (E.serves_iff w t xs s x y hu hc service hs hn hl r hr g v).mp (h r hr)
  · intro h r hr
    exact (E.serves_iff w t xs s x y hu hc service hs hn hl r hr g v).mpr
      (h _ ((budget_list w t xs hx hn _).mpr ⟨r,hr,rfl⟩))

end GI.Position.Batches.Context.Corrections
