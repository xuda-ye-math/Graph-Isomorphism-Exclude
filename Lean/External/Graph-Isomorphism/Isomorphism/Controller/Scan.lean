module

public import Isomorphism.Controller.Bounds

@[expose] public section

/-!
# Descending scans with a growing partial matching

The same loop proof handles candidate targets in a row and source
vertices in the outer traversal. It tracks the sum of the credits of
the visited indices, including iterations that do not make a call.
-/

namespace GI.Graph.Greedy

open RAM

variable {n d : ℕ} {G H : SimpleGraph (Fin n)}

def portion (charge : Fin n → ℕ) (j : ℕ) (h : j ≤ n) : ℕ :=
  (List.ofFn fun i : Fin j => charge (i.castLE h)).sum

theorem portion_succ (charge : Fin n → ℕ) (j : ℕ) (h : j+1 ≤ n) :
    portion charge (j+1) h = portion charge j (by omega) + charge ⟨j,h⟩ := by
  unfold portion
  rw [List.ofFn_succ',List.concat_eq_append,List.sum_append,List.sum_singleton]
  rfl

theorem portion_all (charge : Fin n → ℕ) : portion charge n le_rfl = ∑ i, charge i := by
  unfold portion
  rw [Fin.sum_ofFn]
  rfl

def descend (key : ℕ) (body : Block) : Block :=
  .loop (.nonempty key) (.seq body (.basic (.op (.pop key))))

def scan (key : ℕ) (body : Block) : Block := .seq (.basic (copy 7 key 6)) (descend key body)

variable {port : Request d → State → State → Prop} {key fee : ℕ} {body : Block}

def Iteration (port : Request d → State → State → Prop) (key : ℕ) (body : Block)
    (layout : Matching G H → State) (done : Matching G H → Fin n → Prop)
    (charge : Fin n → ℕ) (fee : ℕ) : Prop :=
  ∀ (p : Matching G H), p.Viable → ∀ i : Fin n,
    ∃ q : Matching G H, q.Extends p ∧ q.Viable ∧ done q i ∧
      ExecutesAt G H port body ((layout p).set key (ones (i.val+1)))
        ((layout q).set key (ones (i.val+1))) fee (charge i)

variable {layout : Matching G H → State} {done : Matching G H → Fin n → Prop}
  {charge : Fin n → ℕ}

theorem descend_run (vacant : ∀ p, (layout p).reg key = [])
    (closed : ∀ {p q i}, done p i → q.Extends p → done q i)
    (step : Iteration port key body layout done charge fee)
    (j : ℕ) (h : j ≤ n) (p : Matching G H) (hp : p.Viable) :
    ∃ q : Matching G H, q.Extends p ∧ q.Viable ∧ (∀ i, i.val < j → done q i) ∧
      ExecutesAt G H port (descend key body) ((layout p).set key (ones j))
        (layout q) (j*(fee+3)+1) (portion charge j h) := by
  induction j generalizing p with
  | zero =>
    refine ⟨p,p.extends_refl,hp,fun i hi => by omega,?_⟩
    rw [ones_zero,(layout p).set_eq (vacant p),Nat.zero_mul]
    exact ExecutesAt.stop (by simp [Test.eval,vacant p])
  | succ j ih =>
    let x : Fin n := ⟨j,h⟩
    obtain ⟨mid,hm,hv,hx,e⟩ := step p hp x
    obtain ⟨q,eq,hq,rest,tail⟩ := ih (by omega) mid hv
    refine ⟨q,eq.trans hm,hq,?_,?_⟩
    · intro i hi
      by_cases lt : i.val < j
      · exact rest i lt
      · have ix : i = x := Fin.ext (by change i.val = j; omega)
        rw [ix]
        exact closed hx eq
    · have pop : Executes (.op (.pop key)) ((layout mid).set key (ones (j+1)))
          ((layout mid).set key (ones j)) 1 := by
        simpa [Op.apply,Op.cost,ones_succ] using
          Executes.op ((layout mid).set key (ones (j+1))) (.pop key)
      have run := ExecutesAt.step (test := .nonempty key)
        (by simp [Test.eval,x,ones_succ]) (e.seq (.basic pop.within)) tail
      rw [Nat.succ_mul,portion_succ]
      exact run.mono (by omega) (by change charge x + 0 + _ ≤ _ + charge x; omega)

theorem scan_run (hk : key = 3 ∨ key = 9)
    (vacant : ∀ p, (layout p).reg key = [])
    (size : ∀ p, (layout p).reg 7 = ones n) (clean : ∀ p, (layout p).reg 6 = [])
    (closed : ∀ {p q i}, done p i → q.Extends p → done q i)
    (step : Iteration port key body layout done charge fee)
    (p : Matching G H) (hp : p.Viable) :
    ∃ q : Matching G H, q.Extends p ∧ q.Viable ∧ (∀ i, done q i) ∧
      ExecutesAt G H port (scan key body) (layout p) (layout q)
        (GraphControl.tableFee n fee) (∑ i, charge i) := by
  obtain ⟨q,eq,hq,all,e⟩ := descend_run (done := done) vacant @closed step n le_rfl p hp
  have cp := copy_exec (layout p) (i := 7) (j := key) (k := 6) (by omega) (by decide)
    (by omega) (clean p)
  rw [size p,vacant p,List.append_nil,ones_length] at cp
  rw [portion_all] at e
  exact ⟨q,eq,hq,fun i => all i i.isLt,
    ((ExecutesAt.basic cp.within).seq e).mono (by unfold GraphControl.tableFee; omega) (by omega)⟩

end GI.Graph.Greedy
