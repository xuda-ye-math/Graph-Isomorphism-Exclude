module

public import GIMachine.Stacks.Restrict

@[expose] public section

/-!
# A machine with finite working alphabets and the same running time
-/

noncomputable section

namespace GI.RAM.Stacks

namespace FiniteLetters

open Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : FinTM2)

def domain : Set (Sigma M.Γ) :=
  Set.range (@Sigma.mk M.K M.Γ M.k₀) ∪ Set.range (@Sigma.mk M.K M.Γ M.k₁) ∪
    ⋃ l, pushes (M.m l)

theorem domain_finite [Finite (M.Γ M.k₁)] : (domain M).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_iUnion fun _ => finite _)

theorem supports (l : M.Λ) : pushes (M.m l) ⊆ domain M :=
  fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨l,h⟩)

def enter : M.Γ M.k₀ ≃ Letters (domain M) M.k₀ where
  toFun x := ⟨x,Or.inl (Or.inl ⟨x,rfl⟩)⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

def leave : M.Γ M.k₁ ≃ Letters (domain M) M.k₁ where
  toFun x := ⟨x,Or.inl (Or.inr ⟨x,rfl⟩)⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

def machine : FinTM2 where
  K := M.K
  k₀ := M.k₀
  k₁ := M.k₁
  Γ := Letters (domain M)
  Λ := M.Λ
  main := M.main
  σ := M.σ
  initialState := M.initialState
  Γk₀Fin := Fintype.ofEquiv _ (enter M)
  m := table (domain M) M.m (supports M)

theorem alphabets [Finite (M.Γ M.k₁)] (k : (machine M).K) :
    Finite ((machine M).Γ k) :=
  finite_letters _ (domain_finite M) k

theorem init (x : List (M.Γ M.k₀)) :
    cfg (domain M) (initList (machine M) (x.map (enter M))) = initList M x := by
  refine congrArg (fun data => TM2.Cfg.mk (some M.main) M.initialState data) ?_
  funext k
  by_cases h : k = M.k₀
  · subst k
    change ((initList (machine M) (x.map (enter M))).stk (machine M).k₀).map
      (project (domain M) M.k₀) = _
    simp only [initList]
    change (x.map (enter M)).map (project (domain M) M.k₀) = x
    rw [List.map_map]
    exact List.map_id x
  · simp [forget,initList,machine,h]

theorem halt (y : List (M.Γ M.k₁)) :
    cfg (domain M) (haltList (machine M) (y.map (leave M))) = haltList M y := by
  refine congrArg (fun data => TM2.Cfg.mk none M.initialState data) ?_
  funext k
  by_cases h : k = M.k₁
  · subst k
    change ((haltList (machine M) (y.map (leave M))).stk (machine M).k₁).map
      (project (domain M) M.k₁) = _
    simp only [haltList]
    change (y.map (leave M)).map (project (domain M) M.k₁) = y
    rw [List.map_map]
    exact List.map_id y
  · simp [forget,haltList,machine,h]

def run {x : List (M.Γ M.k₀)} {y : List (M.Γ M.k₁)} {n : ℕ}
    (h : TM2OutputsInTime M x (some y) n) :
    TM2OutputsInTime (machine M) (x.map (enter M)) (some (y.map (leave M))) n where
  steps := h.steps
  steps_le_m := h.steps_le_m
  evals_in_steps := by
    have ht := iterate (domain M) M.m (supports M) h.steps
      (some (initList (machine M) (x.map (enter M))))
    have hc := congrArg ((flip bind M.step)^[h.steps]) (congrArg some (init M x))
    have he := ht.trans (hc.trans h.evals_in_steps)
    apply Option.map_injective (cfg_injective (Λ := M.Λ) (σ := M.σ) (domain M))
    exact he.trans (congrArg some (halt M y)).symm

end FiniteLetters

end GI.RAM.Stacks
