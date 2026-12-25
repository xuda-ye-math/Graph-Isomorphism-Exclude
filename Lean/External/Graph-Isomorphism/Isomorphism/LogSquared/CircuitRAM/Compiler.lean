module

public import Isomorphism.LogSquared.CircuitRAM.Operands

@[expose] public section

/-! # Assigning only backward addresses and evaluating the resulting program -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4500

namespace GI.LogSquared.StraightLine

open GI.Sift
open scoped _root_.Classical

variable {G : Type} [Group G] (s t : List G)

def earlier (i : Fin t.length) := (1 :: s) ++ t.take i.val

theorem names (h : Trace (stock {1} s) t) (i : Fin t.length) :
    Triple (earlier s t i) (t.get i) := by
  have e : t = t.take i.val ++ t.get i :: t.drop (i.val+1) := by
    conv_lhs => rw [← List.take_append_drop i.val t]
    rw [List.drop_eq_getElem_cons i.isLt]
    rfl
  have inc : ∀ x ∈ stock (stock {(1 : G)} s) (t.take i.val), x ∈ earlier s t i := by
    simp only [stock,Set.mem_ofPred_eq,Set.mem_singleton_iff,earlier,List.mem_append,
      List.mem_cons,imp_self,implies_true]
  obtain ⟨a,ha,b,hb,c,hc,eq⟩ := h _ _ _ e
  obtain ⟨j,ej⟩ := List.mem_iff_get.mp (inc a ha)
  obtain ⟨k,ek⟩ := List.mem_iff_get.mp (inc b hb)
  obtain ⟨r,er⟩ := List.mem_iff_get.mp (inc c hc)
  exact ⟨j,k,r,by rw [matchesGate,ej,ek,er,eq]⟩

def op (h : Trace (stock {1} s) t) (i : Fin t.length) : Instruction :=
  instruction (earlier s t i) (t.get i) (names s t h i)

def compile (h : Trace (stock {1} s) t) : List Instruction := List.ofFn (op s t h)

theorem execute (a : List G) (p : Fin t.length → Instruction)
    (h : ∀ i, advance (a ++ t.take i.val) (p i) = (a ++ t.take i.val) ++ [t.get i]) :
    (List.ofFn p).foldl advance a = a ++ t := by
  induction t generalizing a with
  | nil => simp
  | cons x t ih =>
    rw [List.ofFn_succ,List.foldl_cons]
    have e : advance a (p 0) = a ++ [x] := by simpa using h 0
    rw [e,ih (a ++ [x]) (fun i => p i.succ)]
    · simp
    · intro i
      simpa only [List.take_succ_cons,Fin.val_succ,show (x :: t).get i.succ = t.get i from rfl,
        List.append_assoc,
        List.singleton_append] using h i.succ

variable (h : Trace (stock {1} s) t)

theorem writes : run s (compile s t h) = (1 :: s) ++ t :=
  execute t (1 :: s) (op s t h) (fun i => append_value _ _ (names s t h i))

theorem bounded : LegalProgram s.length (compile s t h) := by
  intro i
  have hi : i.val < t.length := by simpa [compile] using i.isLt
  let j := (⟨i.val,hi⟩ : Fin t.length)
  have e : (earlier s t j).length = 1+s.length+i.val := by
    simp only [earlier,List.length_append,List.length_cons,List.length_take,j,
      min_eq_left hi.le,Nat.add_comm 1 s.length]
  rw [← e]
  have f : (compile s t h).get i = op s t h j := by
    change (List.ofFn (op s t h))[i.val]'i.isLt = _
    exact List.getElem_ofFn (f := op s t h) (i := i.val) (h := i.isLt)
  rw [f]
  exact legal _ _ (names s t h j)

end GI.LogSquared.StraightLine
end
