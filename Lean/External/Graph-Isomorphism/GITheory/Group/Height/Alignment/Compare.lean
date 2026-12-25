module

public import GITheory.Group.Height.Alignment.ResidualLists

@[expose] public section

/-!
# Kernel comparisons from row and residual generators

To decide selection it suffices to compare residual kernels to main
kernels. Membership in a main kernel is tested by commutators with
the supported generators. A generating list for that centralizer is
therefore unnecessary.
-/

namespace GI.Height.Alignment

open Function GI.Faithful.Linked Subgroup
open scoped commutatorElement

namespace Links

variable {K I : Type} [Group K] {A : I → Type} [∀ i, Group (A i)] (L : Links K A)
    (i : I) (l : List K) (hl : (listGroup l).map (L.row i) = L.W i)

include hl

theorem main_list (x : K) :
    x ∈ (L.main i).ker ↔ ∀ y ∈ l, ⁅y,x⁆ ∈ (L.row i).ker := by
  rw [MonoidHom.mem_ker,main,MonoidHom.comp_apply,mainMap,← MonoidHom.mem_ker,
    QuotientGroup.ker_mk',← hl,listGroup,MonoidHom.map_closure,centralizer_closure,
    mem_centralizer_iff]
  constructor
  · intro h y hy
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact h _ ⟨y,hy,rfl⟩
  rintro h _ ⟨y,hy,rfl⟩
  have he := h y hy
  rwa [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at he

theorem remainder_list (k : List K) (hk : listGroup k = (L.row i).ker) :
    (L.remainder i).ker = listGroup (l ++ k) := by
  rw [listGroup_append,hk,← Subgroup.comap_map_eq,hl]
  exact Subgroup.ext fun x => L.remainder_iff i x

end Links

namespace Copies

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] [Fintype X] [DecidableEq X]
    (P : Projection G Q I X)

def fixes (i : I) (x : P.top.ker) : Bool :=
  decide (∀ a, P.owner a = i → P.points x.val a = a)

theorem fixes_iff (i : I) (x : P.top.ker) :
    fixes P i x = true ↔ x ∈ P.original.null i := by
  rw [fixes,decide_eq_true_eq]
  exact ⟨fun h => ⟨x.property,fun a ha => (P.fixed_iff _ _).mpr (h a ha)⟩,
    fun h a ha => (P.fixed_iff _ _).mp (h.2 a ha)⟩

variable (b : I → Bool) (l k : I → List P.top.ker)

def centralizes (i : I) (x : P.top.ker) : Bool :=
  (keep (P := P) b l i).all fun y => fixes P i ⁅y,x⁆

def below (i j : I) : Bool :=
  (keep (P := P) b l j ++ k j).all (centralizes P b l i)

def select (order : List I) (i : I) : Bool := order.all fun j => !below P b l k i j

def generators (order : List I) :=
  residualLists P order (select P b l k order) l

end Copies

namespace Schedule

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] [Finite G]
    {P : Projection G Q I X} {Φ : ℝ} (s : Schedule P Φ)
    (b : I → Bool) (hb : ∀ i, b i = true ↔ Marked (P.original.Factor i) Φ)
    (l : I → List P.top.ker) (hl : ∀ i, listGroup (l i) = residual (s.level i) P.top.ker)
    (k : I → List P.top.ker) (hk : ∀ i, listGroup (k i) = P.original.null i)

include hb hl

omit [DecidableEq I] in
theorem marked_image (i : I) :
    (listGroup (Copies.keep (P := P) b l i)).map (P.original.coordinate i) = s.links.W i := by
  apply s.keep_image l hl
  · intro h
    rw [s.cut_eq,cut,ite_eq_left ((hb i).mp h)]
  intro h
  rw [s.cut_eq,cut,ite_eq_right (mt (hb i).mpr h)]

variable [Fintype X] [DecidableEq X]

theorem centralizes_iff (i : I) (x : P.top.ker) :
    Copies.centralizes P b l i x = true ↔ x ∈ (s.links.main i).ker := by
  rw [Copies.centralizes,List.all_eq_true]
  refine Iff.trans ?_ (s.links.main_list i _ (s.marked_image b hb l hl i) x).symm
  exact forall_congr' fun y => forall_congr' fun _ => (Copies.fixes_iff P i _).trans
    ((SetLike.ext_iff.mp (P.original.coordinate_ker i)) _).symm

include hk

omit [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem remainder_list (i : I) :
    (s.links.remainder i).ker = listGroup (Copies.keep (P := P) b l i ++ k i) :=
  s.links.remainder_list i _ (s.marked_image b hb l hl i) (k i)
    ((hk i).trans (P.original.coordinate_ker i).symm)

theorem below_iff (i j : I) :
    Copies.below P b l k i j = true ↔ (s.links.remainder j).ker ≤ (s.links.main i).ker := by
  rw [Copies.below,List.all_eq_true,s.remainder_list b hb l hl k hk]
  constructor
  · intro h
    apply (Subgroup.closure_le _).mpr
    exact fun x hx => (s.centralizes_iff b hb l hl i x).mp (h x hx)
  exact fun h x hx => (s.centralizes_iff b hb l hl i x).mpr (h (Subgroup.subset_closure hx))

variable (order : List I) (ho : ∀ i, i ∈ order)

include ho

theorem select_iff (i : I) : Copies.select P b l k order i = true ↔ s.links.Selected i := by
  rw [Copies.select,List.all_eq_true,s.links.selected_iff]
  simp only [Bool.not_eq_true',← Bool.not_eq_true,s.below_iff b hb l hl k hk,ho,forall_const]

theorem generators_eq [Finite I] : listGroup (Copies.generators P b l k order) = s.denominator :=
  s.residualLists_eq l hl order ho _ (s.select_iff b hb l hl k hk order ho)

end Schedule
end GI.Height.Alignment
