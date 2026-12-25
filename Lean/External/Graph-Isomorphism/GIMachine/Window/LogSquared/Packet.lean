module

public import GIMachine.Window.LogSquared.Adapter

@[expose] public section

/-!
# Clean window service on the original bit packets

Neither the solver state nor its size parameter is an input to the caller.
The two conversions and both erasures are part of the same execution.
-/

namespace GI.Faithful.Window.HJ
open RAM RAM.Stacks LogSquaredBudget

theorem erase (p : Ports) {s : RAM.State} (hs : p.ready s) (u v w : Bits) :
    RunsTo (.seq (clear (inner p).output) (clear p.input))
      (((s.set p.input u).set (inner p).output v).set p.output w)
      (s.set p.output w) (1+(2*v.length+1)+(2*u.length+1)) := by
  have li := p.reserve
  have lo := p.reserveOut
  let j := (inner p).output
  have hj : j = p.first+1 := rfl
  have e : (s.set p.input u).reg j = [] := (nested p hs u).2.1
  have first := (clear_exec (((s.set p.input u).set j v).set p.output w) j v
    (by rw [RAM.State.set_other _ (show j ≠ p.output by omega),RAM.State.set_here])).within
  rw [RAM.State.swap_set _ (show p.output ≠ j by omega),RAM.State.set_set,
    RAM.State.set_eq _ e] at first
  have last := (clear_exec ((s.set p.input u).set p.output w) p.input u
    (by rw [RAM.State.set_other _ p.apart,RAM.State.set_here])).within
  rw [RAM.State.swap_set _ p.apart.symm,RAM.State.set_set,RAM.State.set_eq _ hs.1] at last
  exact first.seq last

def charge (A k B l T i j : ℕ) :=
  1+(1+(1+A*(i+1)^k+T)+B*(i+j+1)^l)+(1+(2*j+1)+(2*i+1))

theorem packet_price (A k B l a b e f g h : ℕ) :
    ∃ c d, ∀ n i j, i ≤ LogSquaredBudget e f n n → j ≤ LogSquaredBudget g h n n →
      charge A k B l (LogSquaredBudget a b n n) i j ≤ LogSquaredBudget c d n n := by
  refine' ⟨_,_,?_⟩
  rotate_left 2
  intro n i j hi hj
  have hc := fun x => constant x n n
  have ht : LogSquaredBudget a b n n ≤ LogSquaredBudget a b n n := le_rfl
  have hstart := sum (sum (hc 1) (product (hc A) (power (sum hi (hc 1)) k))) ht
  have hend := product (hc B) (power (sum (sum hi hj) (hc 1)) l)
  have clean := sum (sum (hc 1) (sum (product (hc 2) hj) (hc 1)))
    (sum (product (hc 2) hi) (hc 1))
  unfold charge
  have norm := sum (sum (hc 1) (sum (sum (hc 1) hstart) hend)) clean
  exact norm

def Packet (p : Ports) (code : RAM.Program) (q : Task) (T : ℕ) : Prop :=
  ∃ r : q.Reply, q.Valid r ∧ (∀ z, r = some z → z.generators.length ≤ q.n^2) ∧
    ∀ s, p.ready s → RunsTo code (s.set p.input q.encode) (s.set p.output (q.respond r)) T

theorem Strings.preparedPacket {P : Lang.Program} {f : ℕ} (h : Strings P f) (p : Ports) :
    ∃ code a b, ∀ q : Task, Prepared q (directList q) → q.encode.length ≤ q.size^11 →
      Packet p code q (LogSquaredBudget a b q.n q.n) := by
  obtain ⟨call,a,b,solve⟩ := h.install (inner p)
  obtain ⟨pre,A,k,start⟩ := prepare p
  obtain ⟨post,B,l,stop⟩ := finish p
  obtain ⟨c,d,price⟩ := packet_price A k B l a b ((0+0)*11) ((16+1+1)*11) (0+0) (2+40)
  refine ⟨.seq (.seq (.seq pre call) post) (.seq (clear (inner p).output) (clear p.input)),
    c,d,fun q readyList bits => ?_⟩
  obtain ⟨r,hr,hl,run⟩ := solve _ _ readyList
  refine ⟨r,hr,hl,fun s hs => ?_⟩
  have ready := nested p hs q.encode
  have enter := (start q s hs).seq (run _ ready)
  have hn : q.n ≤ LogSquaredBudget 0 1 q.n q.n := by simp [LogSquaredBudget]
  have hi := bits.trans (power (sum (constant 16 q.n q.n) hn) 11)
  have ho : readout q (wire q r) := ⟨r,rfl,hr,hl⟩
  have hj : (respond q r).length ≤ LogSquaredBudget (0+0) (2+40) q.n q.n :=
    (Binary.width (Machine.ValueEntry.message (wire q r))).trans
      (product (constant 2 q.n q.n) (message_bound (small_reply r) (reply_weight ho)))
  exact (((enter.seq (stop q r s hs)).seq (erase p hs _ _ _))).mono
    (price q.n _ _ hi hj)

theorem Strings.packet {P : Lang.Program} {f : ℕ} (h : Strings P f) (p : Ports) :
    ∃ code a b, ∀ q : Task, q.gens.length ≤ 2*q.n →
      Packet p code q (LogSquaredBudget a b q.n q.n) := by
  obtain ⟨code,a,b,run⟩ := h.preparedPacket p
  exact ⟨code,a,b,fun q hq => run q (direct_ready q hq) (q.request_size hq)⟩

open GI.Tables in
theorem quadratic_request (q : Task) (hq : q.gens.length ≤ q.n^2) :
    q.encode.length ≤ q.size^11 := by
  have hs : q.n ≤ q.size := (Nat.le_succ _).trans q.degree
  have h₂ : 2 ≤ q.size := le_trans (by decide) q.small
  have hh : q.gens.length ≤ q.size^4 :=
    (hq.trans (Nat.pow_le_pow_left hs _)).trans (Nat.pow_le_pow_right (by omega) (by decide))
  rw [Task.encode,List.length_append,List.length_append,Codec.nat_length,List.length_ofFn]
  have hu := q.coset_bound ⟨q.gens,q.shift⟩ hh
  exact Size.plus h₂ (Size.plus h₂ (Size.one q.degree) hu) (Size.one hs)

theorem Strings.quadraticPacket {P : Lang.Program} {f : ℕ} (h : Strings P f) (p : Ports) :
    ∃ code a b, ∀ q : Task, q.gens.length ≤ q.n^2 →
      Packet p code q (LogSquaredBudget a b q.n q.n) := by
  obtain ⟨code,a,b,run⟩ := h.preparedPacket p
  refine ⟨code,a,b,fun q hq => run q ?_ (quadratic_request q hq)⟩
  by_cases hn : q.n < 2
  · exact direct_ready q (hq.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hn.le))
  · rw [directList,ite_eq_right hn]
    exact ⟨rfl,hq⟩

theorem Strings.directPacket {P : Lang.Program} {f : ℕ} (h : Strings P f) (p : Ports) (k : ℕ) :
    ∃ code a b, ∀ d N (x : Input d), x.degree ≤ domain d N ^ k →
      Packet p code (task x) (LogSquaredBudget a b N d) := by
  obtain ⟨code,a,b,solve⟩ := h.packet p
  refine ⟨code,coefficient (k*2) a + (k*2)*b,
    128*coefficient (k*2) a + (2*(k*2)+3)*b,fun d N x hx => ?_⟩
  obtain ⟨r,hr,hl,run⟩ := solve _ (task_length x)
  exact ⟨r,hr,hl,fun s hs => (run s hs).mono (domain_price (square_domain hx) a b)⟩

end GI.Faithful.Window.HJ
