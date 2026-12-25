module

public import Isomorphism.SingleExponential.Auxiliary.Tests

@[expose] public section

/-!
# Closed execution for an exponentially bounded group

The small procedure receives the ordinary input formulas only. An
absolute exponent controls the group-order test. Its capped traversal
has exactly the output order of the mathematical scan. The bit bound
includes every rejection, sifting and the final serialized unit.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful GI.Auxiliary.SingleExponential

def scan : Solver := fun p _ => GI.Auxiliary.scanSolver (Module.Basis.singleton (Fin 1) (ZMod p))

namespace Job

variable (j : Job)

abbrev physical (aux : Solver) := corrected j.q j.e (j.call aux)

theorem physical_projects (aux : Solver) :
    (j.physical aux).forget.answer = (j.call aux).answer :=
  corrected_exact j.q j.e _

theorem scan_eq (cap : ℕ) (h : Nat.card j.G ≤ cap) :
    Small.solve j.q j.e cap h = j.physical scan := by
  have he : Small.compressed j.q j.e cap h = j.call scan := by
    have t : (Small.compressed j.q j.e cap h).answer = (j.call scan).answer := by
      have eq := Small.ordered j.q j.e cap h
      rwa [Small.solve,corrected_exact] at eq
    have ext (a b : j.q.Reply) (h : a.answer = b.answer) : a = b := by
      cases a
      cases b
      exact GI.Auxiliary.Input.Reply.mk.injEq .. |>.mpr h
    exact ext _ _ t
  rw [Small.solve,he]

end Job

variable {α : Type} {Γ : Context α} {x : α → Job}

theorem compiled {f : α → Bits} {s : α → ℕ} (w : Word Γ f) (L : Layout Γ) :
    ∃ (p : Program) (a b : ℕ), ∀ (t : State) (i : α) (N : ℕ),
      Ready L t i (2^(s i)*(N+2)) →
        RunsTo p t (t.set L.dst (f i ++ t.reg L.dst)) (2^(a*s i)*(N+2)^b) := by
  obtain ⟨p,A,k,h⟩ := w.compile L.reg L.dst L.base L.below L.output L.apart
  refine ⟨p,k,A+2*k,?_⟩
  intro t i N hr
  apply (h t i _ hr.read hr.bound hr.free).mono
  have ha : A ≤ (N+2)^A := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
  have hbase : 2 ^ s i * (N+2) + 1 ≤ 2 ^ s i * (N+2)^2 := by
    rw [pow_two,← Nat.mul_assoc]
    have : 0 < 2 ^ s i * (N+2) := by positivity
    exact (Nat.add_le_add_left this _).trans ((Nat.mul_two _).ge.trans
      (Nat.mul_le_mul_left _ (by omega)))
  apply (Nat.mul_le_mul ha (Nat.pow_le_pow_left hbase k)).trans
  rw [mul_pow,← pow_mul,← pow_mul,pow_add,Nat.mul_comm (s i) k,mul_left_comm]

namespace Access

variable (h : Access Γ x)
include h

theorem affordable {cap : α → ℕ} (hc : Num Γ cap) :
    Num Γ (fun i => bit (Nat.card (x i).G ≤ cap i)) :=
  ScanRAM.affordable (fun i => (x i).u) (fun i => (x i).faithful)
    (fun i => (x i).q.gens) h.size hc h.generators (fun i => (x i).q.top)

theorem bounded {cap : α → ℕ} (hc : Num Γ cap) (hs : ∀ i, Nat.card (x i).G ≤ cap i) :
    Word Γ (fun i => (x i).encode ((x i).physical scan)) :=
  (small_word h.tests h.size hc hs h.generators).congr fun i =>
    congrArg (x i).encode ((x i).scan_eq _ (hs i))

theorem small (c : ℕ) (hs : ∀ i, Nat.card (x i).G ≤ 2^(c*(x i).degree)) :
    Word Γ (fun i => (x i).encode ((x i).physical scan)) := by
  obtain ⟨b,hb,le⟩ := h.budget
  have pow (k : ℕ) : Num Γ (fun i => (b i)^k) := by
    induction k with
    | zero => exact (Num.const _ 1).congr fun _ => (pow_zero _).symm
    | succ k ih => exact (ih.mul hb).congr fun _ => (pow_succ _ _).symm
  apply h.bounded (pow c)
  intro i
  apply (hs i).trans
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (le i) _

theorem execute (c : ℕ) (hs : ∀ i, Nat.card (x i).G ≤ 2^(c*(x i).degree))
    (L : Layout Γ) :
    ∃ (p : Program) (a b : ℕ), ∀ (t : State) (i : α) (N : ℕ),
      Ready L t i (2^(x i).degree*(N+2)) →
        RunsTo p t (t.set L.dst ((x i).encode ((x i).physical scan) ++ t.reg L.dst))
          (2^(a*(x i).degree)*(N+2)^b) :=
  compiled (s := fun i => (x i).degree) (h.small c hs) L

theorem corrected_word {aux : Solver} (run : Physical aux) :
    Word Γ (fun i => (x i).encode ((x i).physical aux)) :=
  recover_word h.tests h.size (fun i => (x i).call aux) (run h)

end Access
end GI.RAM.Auxiliary.SingleExponential
