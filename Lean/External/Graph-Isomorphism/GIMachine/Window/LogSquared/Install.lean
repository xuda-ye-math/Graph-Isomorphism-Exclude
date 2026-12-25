module

public import GIMachine.Window.LogSquared.Cost
public import GIMachine.Window.LogSquared.Simulate

@[expose] public section

/-!
# Full coset transport in a reusable deterministic bit block

Only the prepared question crosses the input port. The abstract answer
is reconstructed from the output, with no access to an oracle, the
classification witness, the search price or a promised degree.
-/

namespace GI.Faithful.Window.HJ

open Machine.ValueEntry RAM RAM.Stacks LogSquaredBudget

def ask (q : Task) (s : List (Perm q.n)) : Bits :=
  Binary.word (message (request q s))

def respond (q : Task) (r : q.Reply) : Bits :=
  Binary.word (message (wire q r))

def Solved (ports : Ports) (code : RAM.Program) (q : Task) (s : List (Perm q.n)) (B : ℕ) : Prop :=
  ∃ r : q.Reply, q.Valid r ∧ (∀ z, r = some z → z.generators.length ≤ q.n^2) ∧
    ∀ st, ports.ready st →
      RunsTo code (st.set ports.input (ask q s)) (st.set ports.output (respond q r)) B

theorem Strings.install {P : Lang.Program} {f : ℕ} (h : Strings P f) (ports : Ports) :
    ∃ code a b, ∀ (q : Task) (s : List (Perm q.n)), Prepared q s →
      Solved ports code q s (LogSquaredBudget a b q.n q.n) := by
  obtain ⟨a,b,hw⟩ := h.windows
  obtain ⟨code,A,B,simulate⟩ :=
    Inherited.machine_block (wrap (program P f)) ports
  obtain ⟨c,d,price⟩ := local_price a b (P.degree+2) A B
  refine ⟨code,c,d,fun q s hs => ?_⟩
  have listed : ∀ v t, readout q v ∧ t ≤ LogSquaredBudget a b q.n q.n →
      ∃ l, v = Cited.Val.list l := by
    rintro v t ⟨⟨r,rfl,_⟩,_⟩
    cases r <;> exact ⟨_,rfl⟩
  obtain ⟨fuel,mem,r,T,w,t,hr,⟨ho,ht⟩,hbits,hlen,hT⟩ := wrapper (hw q s hs) listed
  have hp := price q s w t T hs ho ht hT
  have run := simulate _ _ _ _ _ hr
  rw [hbits,hlen] at run
  obtain ⟨z,rfl,hz,hshort⟩ := ho
  exact ⟨z,hz,hshort,fun st hst => (run st hst).mono hp⟩

theorem domain_price {n d N k : ℕ} (h : n ≤ domain d N ^ k) (a b : ℕ) :
    LogSquaredBudget a b n n ≤
      LogSquaredBudget (coefficient k a + k*b)
        (128 * coefficient k a + (2*k+3)*b) N d := by
  have hn := h.trans (power (domain_le d N) k)
  simpa only [LogSquaredBudget,one_mul,add_zero,show 2*k+2+1 = 2*k+3 by omega] using
    product (direct_search h a) (power (sum hn (constant 2 N d)) b)

theorem Strings.square {P : Lang.Program} {f : ℕ} (h : Strings P f) (ports : Ports) (k : ℕ) :
    ∃ code a b, ∀ d N (x : Input d), x.degree ≤ domain d N ^ k →
      Solved ports code (task x) (directList (task x)) (LogSquaredBudget a b N d) := by
  obtain ⟨code,a,b,hc⟩ := h.install ports
  refine ⟨code,coefficient (k*2) a + (k*2)*b,
    128*coefficient (k*2) a + (2*(k*2)+3)*b,fun d N x hx => ?_⟩
  obtain ⟨r,hr,hl,run⟩ := hc _ _ (square_ready x)
  exact ⟨r,hr,hl,fun st hst => (run st hst).mono (domain_price (square_domain hx) a b)⟩

end GI.Faithful.Window.HJ
