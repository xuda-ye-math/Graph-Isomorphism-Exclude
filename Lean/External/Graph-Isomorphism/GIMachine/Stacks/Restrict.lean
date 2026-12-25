module

public import GIMachine.Stacks.Letters

@[expose] public section

/-!
# Restriction to a sufficient alphabet preserves each transition
-/

noncomputable section

namespace GI.RAM.Stacks

namespace FiniteLetters

open Turing

variable {K Λ σ : Type} {Γ : K → Type}

variable (S : Set (Sigma Γ))

abbrev Store (Γ : K → Type) := ∀ k, List (Γ k)

def forget (w : Store (Letters S)) : Store Γ := fun k => (w k).map (project S k)

def cfg (c : TM2.Cfg (Letters S) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l,c.var,forget S c.stk⟩

theorem cfg_injective : Function.Injective (cfg (Λ := Λ) (σ := σ) S) := by
  rintro ⟨l,v,w⟩ ⟨j,u,z⟩ h
  obtain ⟨rfl,rfl,h⟩ := TM2.Cfg.mk.inj h
  have he : w = z := funext fun k =>
    List.map_injective_iff.mpr (show Function.Injective (project S k) from Subtype.val_injective)
      (congrFun h k)
  rw [he]

variable [DecidableEq K]

theorem update (w : Store (Letters S)) (k : K) (x : List (Letters S k)) :
    forget S (Function.update w k x) = Function.update (forget S w) k (x.map (project S k)) := by
  funext j
  by_cases h : j = k
  · subst j
    simp [forget]
  · simp [forget,h]

theorem instruction (q : TM2.Stmt Γ Λ σ) (h : pushes q ⊆ S)
    (v : σ) (w : Store (Letters S)) :
    cfg S (TM2.stepAux (narrow S q h) v w) = TM2.stepAux q v (forget S w) := by
  induction q generalizing v w with
  | push k f q ih =>
    erw [narrow,TM2.stepAux,TM2.stepAux,ih,update,List.map_cons]
    rfl
  | peek k f q ih =>
    erw [narrow,TM2.stepAux,TM2.stepAux,ih]
    simp only [forget,List.head?_map]
  | pop k f q ih =>
    erw [narrow,TM2.stepAux,TM2.stepAux,ih,update]
    simp only [forget,List.head?_map]
    cases w k <;> rfl
  | load f q ih => exact ih h _ _
  | branch f q r ih jh =>
    rw [narrow,TM2.stepAux,TM2.stepAux]
    cases f v
    · exact jh _ _ _
    · exact ih _ _ _
  | goto f => rfl
  | halt => rfl

variable (m : Λ → TM2.Stmt Γ Λ σ) (h : ∀ l, pushes (m l) ⊆ S)

def table (l : Λ) := narrow S (m l) (h l)

theorem transition (c : TM2.Cfg (Letters S) Λ σ) :
    (TM2.step (table S m h) c).map (cfg S) = TM2.step m (cfg S c) := by
  obtain ⟨_|l,v,w⟩ := c
  · rfl
  exact congrArg some (instruction S (m l) (h l) v w)

theorem iterate (n : ℕ) (c : Option (TM2.Cfg (Letters S) Λ σ)) :
    ((flip bind (TM2.step (table S m h)))^[n] c).map (cfg S) =
      (flip bind (TM2.step m))^[n] (c.map (cfg S)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    cases c with
    | none => rfl
    | some c => exact congrArg _ (transition S m h c)

end FiniteLetters

end GI.RAM.Stacks
