module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Pair
public import GITheory.Table.SharedBase

@[expose] public section

/-!
# Recovering an exact diagonal from a projected wreath reply

A quotient reply can twist the base independently at every position.
For each generator we retain the outer permutation and copy one base
entry to every coordinate. We use all choices of that entry. Under
multiplication the choice for the second factor is permuted by the
first factor, so these lists generate all recovered words.
-/

namespace GI.Vector.Homogeneous.Terminal.Diagonal

open GI.Tables

variable {G H : Type} [Group G] [Group H] {q : ℕ}

abbrev Block (G : Type) (q : ℕ) := Wreath G (Fin q)

def copy (i : Fin q) (x : Block G q) : Block G q := ⟨fun _ => x.base i,x.outer⟩

theorem copy_fixed (i : Fin q) {x : Block G q} (h : x ∈ shared G (Fin q)) :
    copy i x = x := Wreath.ext (funext fun j => h i j) rfl

theorem copy_mul (i : Fin q) (x y : Block G q) :
    copy i (x*y) = copy i x * copy (x.outer⁻¹ i) y := rfl

theorem copy_inv (i : Fin q) (x : Block G q) :
    copy i x⁻¹ = (copy (x.outer i) x)⁻¹ := rfl

def letters (l : List (Block G q)) : List (Block G q) :=
  l.flatMap fun x => (List.finRange q).map fun i => copy i x

theorem generated (l : List (Block G q)) {x : Block G q} (hx : x ∈ listGroup l) :
    ∀ i, copy i x ∈ listGroup (letters l) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    intro i
    exact Subgroup.subset_closure (List.mem_flatMap.mpr
      ⟨x,hx,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩)
  | one => exact fun _ => (listGroup (letters l)).one_mem
  | mul x y _ _ ih ik => exact fun i => (listGroup (letters l)).mul_mem (ih i) (ik _)
  | inv x _ ih => exact fun i => (listGroup (letters l)).inv_mem (ih (x.outer i))

def recover (i : Fin q) (z : GeneratorCoset (Block G q)) : GeneratorCoset (Block G q) :=
  ⟨letters z.generators,copy i z.rep⟩

variable {a b : GeneratorCoset (Block G q)}

private theorem subgroup (z : GeneratorCoset (Block G q))
    (ht : ∀ x ∈ z.solutions, ∀ i, copy i x ∈ a.solutions) :
    listGroup (letters z.generators) ≤ listGroup a.generators := by
  apply (Subgroup.closure_le _).mpr
  intro y hy
  obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
  have hu := ht (x * z.rep) ((mul_mem_rightSet _ _ _).mpr (Subgroup.subset_closure hx)) i
  have hr := ht _ (mem_rightSet_self _ _) (x.outer⁻¹ i)
  rw [copy_mul,GeneratorCoset.solutions,rightSet_eq_of_mem hr,mul_mem_rightSet] at hu
  exact hu

theorem exact (i : Fin q) (z : Option (GeneratorCoset (Block G q)))
    (hs : b.solutions ⊆ shared G (Fin q))
    (ht : ∀ x ∈ (GeneratorCoset.interpret z).solutions, ∀ j,
      copy j x ∈ a.solutions ∩ b.solutions)
    (hl : a.solutions ∩ b.solutions ⊆ (GeneratorCoset.interpret z).solutions) :
    (GeneratorCoset.interpret (z.map (recover i))).solutions = a.solutions ∩ b.solutions := by
  cases z with
  | none => exact Set.Subset.antisymm (Set.empty_subset _) hl
  | some z =>
    have hr := ht z.rep (mem_rightSet_self _ _) i
    have hu : listGroup (letters z.generators) ≤
        listGroup a.generators ⊓ listGroup b.generators :=
      le_inf (subgroup z fun x hx k => (ht x hx k).1)
        (subgroup z fun x hx k => (ht x hx k).2)
    apply Set.Subset.antisymm
    · change RightSet (listGroup (letters z.generators)) (copy i z.rep) ⊆
        RightSet (listGroup a.generators) a.rep ∩ RightSet (listGroup b.generators) b.rep
      rw [rightSet_inter _ _ _ _ _ hr]
      exact fun _ h => hu h
    intro x hx
    let g := x * z.rep⁻¹
    have hg : g ∈ listGroup z.generators := hl hx
    have he : x = copy (g.outer i) g * copy i z.rep := by
      calc
        x = copy (g.outer i) x := (copy_fixed _ (hs hx.2)).symm
        _ = copy (g.outer i) (g * z.rep) := by rw [show g * z.rep = x from inv_mul_cancel_right _ _]
        _ = _ := by rw [copy_mul, show g.outer⁻¹ (g.outer i) = i from g.outer.symm_apply_apply i]
    change x ∈ RightSet (listGroup (letters z.generators)) (copy i z.rep)
    exact he.symm ▸ ((mul_mem_rightSet _ _ _).mpr (generated _ hg (g.outer i)))


/-- The first operand contains complete fibers. In the second operand
the bases agree and a common change by a kernel element is allowed. -/
structure Rigid (μ : G →* H) (a b : GeneratorCoset (Block G q)) : Prop where
  full : Stable (Wreath.map (Fin q) μ).ker a.solutions
  shared : b.solutions ⊆ Tables.shared G (Fin q)
  stable : ∀ g ∈ μ.ker, ∀ x ∈ b.solutions, (⟨fun _ => g,1⟩ : Block G q) * x ∈ b.solutions

variable {μ : G →* H}

theorem Rigid.copies (h : Rigid μ a b) (x : Block G q)
    (hx : Wreath.map (Fin q) μ x ∈ (a.project (Wreath.map (Fin q) μ)).solutions ∩
      (b.project (Wreath.map (Fin q) μ)).solutions) (j : Fin q) :
    copy j x ∈ a.solutions ∩ b.solutions := by
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct] at hx
  obtain ⟨⟨y,hy,ey⟩,z,hz,ez⟩ := hx
  let g := x.base j * (z.base j)⁻¹
  have hg : g ∈ μ.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,
      show μ (z.base j) = μ (x.base j) from congrFun (congrArg Wreath.base ez) j,mul_inv_cancel]
  let t : Block G q := ⟨fun _ => g,1⟩
  have ht : t ∈ (Wreath.map (Fin q) μ).ker := (Wreath.map_kernel _ _).mpr ⟨fun _ => hg,rfl⟩
  have ec : copy j x = t * z := by
    refine Wreath.ext ?_ ?_
    · funext i
      change x.base j = (x.base j * (z.base j)⁻¹) * z.base i
      rw [show z.base i = z.base j from h.shared hz i j,inv_mul_cancel_right]
    change x.outer = 1 * z.outer
    rw [one_mul]
    exact congrArg (@Wreath.outer H (Fin q)) ez.symm
  rw [ec]
  refine ⟨?_,h.stable g hg z hz⟩
  have hk : z*y⁻¹ ∈ (Wreath.map (Fin q) μ).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,ey,ez,mul_inv_cancel]
  have hm := h.full hy hk
  rw [inv_mul_cancel_right] at hm
  exact h.full hm ht

theorem Rigid.recover_exact (h : Rigid μ a b) (i : Fin q) (z : Option (GeneratorCoset (Block G q)))
    (hz : (GeneratorCoset.interpret z).solutions = Wreath.map (Fin q) μ ⁻¹'
      ((a.project (Wreath.map (Fin q) μ)).solutions ∩
        (b.project (Wreath.map (Fin q) μ)).solutions)) :
    (GeneratorCoset.interpret (z.map (recover i))).solutions = a.solutions ∩ b.solutions := by
  apply exact i z h.shared
  · rw [hz]
    exact h.copies
  rw [hz,GeneratorCoset.project_correct,GeneratorCoset.project_correct]
  exact fun x hx => ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩

end GI.Vector.Homogeneous.Terminal.Diagonal
