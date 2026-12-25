module

public import GIE.Backend.Translate
public import GIReduce.Vector.Affine.Induced.Route

@[expose] public section

/-! # Returning the leaf answers to the parent without losing a kernel -/

noncomputable section
namespace GIE.Induced

open GI GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Restriction)

theorem sent (i j : C.Row) (g : N.G)
    (h : C.rep i * g * (C.rep j)⁻¹ ∈ C.embed.range) : C.outer.act i g = j := by
  rw [← C.name_eq,C.rep_eq] at h
  rw [Frame.Restriction.name,RightAction.act_mul] at h
  exact C.number.symm.injective ((C.number.symm_apply_apply _).trans h)

variable (v w : N.V)
    (r : C.Row → C.Row → Option (GeneratorCoset C.child.G))
    (hr : ∀ i j, answers (r i j) = {g | C.child.action.act g (C.row v i) = C.row w j})

def entry (i j : C.Row) := (r i j).map (Cells.shift C.embed (C.rep i) (C.rep j))

include hr in
theorem valid :
    Compatible C.outer (fun i j => answers (entry C r i j)) where
  moves i j g hg := by
    obtain ⟨x,_,hx⟩ := (Cells.shift_mem _ _ _ _ _).mp hg
    exact sent C i j g ⟨x,hx⟩
  ternary := by
    intro i i' j j' g h k hg hh hk
    simp only [entry,Cells.shift_answers,hr] at hg hh hk ⊢
    obtain ⟨x,hx,rfl⟩ := hg
    obtain ⟨y,hy,rfl⟩ := hh
    obtain ⟨z,hz,rfl⟩ := hk
    exact ⟨x*y⁻¹*z,C.child.action.vectors.act_ternary hx hy hz,
      (Cells.shift_rectangle _ _ _ _ _ _).symm⟩

def assemble (h : ∀ i j, answers (r i j) =
    {g | C.child.action.act g (C.row v i) = C.row w j}) : Cells N.G C.reps.length :=
  ⟨C.outer,entry C r,valid C v w r h⟩

include hr in
theorem accepts (g : N.G) (i : C.Row) :
    g ∈ answers (entry C r i (C.outer.act i g)) ↔
      C.child.action.act (C.route i g) (C.row v i) = C.row w (C.outer.act i g) := by
  rw [entry,Cells.shift_mem,hr,← C.route_eq]
  simp only [C.faithful.eq_iff,exists_eq_right,Set.mem_ofPred_eq]

include hr in
theorem exact (hs : N.action.Simple) :
    (assemble C v w r hr).solutions = {g | N.action.act g v = w} := by
  ext g
  exact (forall_congr' (accepts C v w r hr g)).trans (C.compare hs v w g)

end GIE.Induced
