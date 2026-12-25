module

public import GIMachine.Window.ProjectList

@[expose] public section

/-!
# Restoring the degree of a coset body

The loop scans one more table than the count in the header. This
last table is the representative and participates in the same
projection as all the generators.
-/

namespace GI.RAM.Window.Projection

variable {n : ℕ}

def counted (ps : List (Table n)) (p : Table n) :=
  (Codec.permutation n).list.put ps ++ (Codec.permutation n).put p

theorem counted_eq (ps : List (Table n)) (p : Table n) :
    counted ps p = Codec.nat.put ps.length ++ records (ps ++ [p]) := by
  change ((Codec.nat.put ps.length ++ records ps) ++ (Codec.permutation n).put p) = _
  rw [List.append_assoc,records,records,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

def readCount := Program.seq (readUnary 0 9) (.seq (copy 9 10 4) (.op (.push 10 true)))

theorem readCount_run (m : ℕ) (s : State) (w : Bits)
    (h : s.reg 0 = Codec.nat.put m ++ w) (h₄ : s.reg 4 = [])
    (h₉ : s.reg 9 = []) (h₁₀ : s.reg 10 = []) :
    Executes readCount s (((s.set 0 w).set 9 (ones m)).set 10 (ones (m+1)))
      (17*m+9) := by
  have he := (readUnary_exec s (show 0 ≠ 9 by decide) m w h).seq
    ((copy_exec ((s.set 0 w).set 9 (ones m ++ s.reg 9)) (show 9 ≠ 10 by decide) (show 9 ≠ 4 by decide)
      (show 10 ≠ 4 by decide) h₄).seq (Executes.op _ (.push 10 true)))
  simp (disch := decide) only [State.set_other,State.set_here,State.set_set,Op.apply,Op.cost,
    h₉,h₁₀,List.append_nil,ones_length] at he
  rw [ones_succ,show 17*m+9 = 1+(4*m+3)+(1+(13*m+3)+1) by omega]
  exact he

def collect := Program.seq readCount scanTables

def collectPrice (n B m : ℕ) := 17*m + (stepPrice n B + 1)*(m+1) + 11

theorem collect_run (ps : List (Table n)) (p : Table n) (s : State) (w : Bits) (B : ℕ)
    (h : s.reg 0 = counted (ps.map (square n)) (square n p) ++ w)
    (hb : (s.reg 0).length ≤ B) (hd : s.reg 7 = ones n)
    (he : clean s) (ho : s.reg 1 = []) (h₈ : s.reg 8 = [])
    (h₉ : s.reg 9 = []) (h₁₀ : s.reg 10 = []) :
    RunsTo collect s (((s.set 0 w).set 8 (records (ps ++ [p])).reverse).set 9 (ones ps.length))
      (collectPrice n B ps.length) := by
  rw [counted_eq,List.append_assoc,List.length_map,
    show ps.map (square n) ++ [square n p] = (ps ++ [p]).map (square n)
      by rw [List.map_append]; rfl] at h
  have hl : (records ((ps ++ [p]).map (square n)) ++ w).length ≤ B := by
    rw [h,List.length_append] at hb
    exact (Nat.le_add_left _ _).trans hb
  have hr := (readCount_run ps.length s _ h he.1.1.2.2 h₉ h₁₀).within.seq
    (scan_run (ps ++ [p]) _ w B (by simp) hl (by simp) hd he ho)
  simp (disch := decide) only [set_order,State.set_set,State.set_other,
    h₈,List.append_nil,List.length_append,List.length_singleton] at hr
  rw [set_order _ (show 8 < 10 by decide),State.set_set,
    set_order _ (show 8 < 9 by decide),State.set_eq _ (show (((s.set 0 w).set 8 (records (ps ++ [p])).reverse).set 9
    (ones ps.length)).reg 10 = [] from h₁₀)] at hr
  exact hr.mono (by unfold collectPrice; omega)

def putCount := Program.seq (transfer 8 1) (prependUnary 9 1)

theorem putCount_run (ps : List (Table n)) (p : Table n) (s : State)
    (ho : s.reg 1 = []) (h₈ : s.reg 8 = []) (h₉ : s.reg 9 = []) :
    RunsTo putCount ((s.set 8 (records (ps ++ [p])).reverse).set 9 (ones ps.length))
      (s.set 1 (counted ps p)) (5*((ps.length+1)*(n+1)^2) + 5*ps.length + 5) := by
  let t := (s.set 8 (records (ps ++ [p])).reverse).set 9 (ones ps.length)
  have hr := (transfer_exec t (show 8 ≠ 1 by decide) (records (ps ++ [p])).reverse (by simp [t])).seq
    (prependUnary_exec _ (show 9 ≠ 1 by decide) ps.length (by simp [t]))
  simp (disch := decide) only [t,List.reverse_reverse,List.length_reverse,set_order,
    State.set_set,State.set_here,State.set_other,ho,List.append_nil] at hr
  rw [State.set_eq _ h₈, State.swap_set _ (show 1 ≠ 9 by decide),State.set_set,
    State.set_set,State.set_eq _ h₉] at hr
  have hl := records_bound (ps ++ [p])
  rw [List.length_append,List.length_singleton] at hl
  rw [counted_eq]
  exact hr.within.mono (by omega)

def body := Program.seq collect putCount

def bodyPrice (n B m : ℕ) := collectPrice n B m + 5*((m+1)*(n+1)^2) + 5*m + 6

theorem body_run (ps : List (Table n)) (p : Table n) (s : State) (w : Bits) (B : ℕ)
    (h : s.reg 0 = counted (ps.map (square n)) (square n p) ++ w)
    (hb : (s.reg 0).length ≤ B) (hd : s.reg 7 = ones n)
    (he : clean s) (ho : s.reg 1 = []) (h₈ : s.reg 8 = [])
    (h₉ : s.reg 9 = []) (h₁₀ : s.reg 10 = []) :
    RunsTo body s ((s.set 0 w).set 1 (counted ps p)) (bodyPrice n B ps.length) := by
  have hr := (collect_run ps p s w B h hb hd he ho h₈ h₉ h₁₀).seq
    (putCount_run ps p _ ho h₈ h₉)
  exact hr.mono (by unfold bodyPrice; omega)

end GI.RAM.Window.Projection
