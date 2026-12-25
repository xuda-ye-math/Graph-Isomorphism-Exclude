module

public import GIMachine.First.Meet.Finish

@[expose] public section

/-!
# Executing the two branches of an intersection

The zero branch makes no requests. The positive branch makes exactly
one request and accepts its actual numbered response. In particular
the code has no access to the abstract operations used to index the log.
-/

namespace GI.RAM.First.Meet.Engine

open Formula GI.Faithful GI.Tables

variable {G : Type} [Group G] {d p n deg : ℕ} {s : State}
    {Q : Type*} {port : Q → State → State → Prop}

theorem pack_run (E : Engine deg) {bits data : Bits}
    (hv : Window.vacant (deg+9) s) (ht : s.reg (30+deg) = bits)
    (hlen : bits.length ≤ n) (hd : data.length ≤ allowance n) :
    RunsTo E.pack.code (s.set 0 data) (s.set 0 (ask data bits)) (E.pack.fee (allowance n)) := by
  have tbl : (s.set 0 data).reg (30+deg) = bits := (State.set_other _ (by omega) _).trans ht
  have h := E.pack.run (s.set 0 data) (allowance n) hd
    (by rw [tbl]; exact hlen.trans (self_allowance n)) (free_high hv (by decide) _)
  rwa [State.set_here,tbl,State.set_set] at h

theorem empty_run (E : Engine deg) {bits data : Bits}
    (hv : Window.vacant (deg+9) s) (ht : s.reg (30+deg) = bits)
    (hlen : bits.length ≤ n) (hd : data.length ≤ allowance n)
    (skip : ask data bits = [false]) :
    ∃ m, Block.Eval port E.code (s.set 0 data) (s.set 0 [false]) m [] ∧ m ≤ E.price n := by
  obtain ⟨m,e,cost⟩ := E.pack_run hv ht hlen hd
  rw [skip] at e
  exact ⟨_,.seq (.basic e) (.branch (.basic (Executes.skip _))),by unfold price; omega⟩

theorem success_run (E : Engine deg) {req reply out : Bits} {q : Q}
    (invoke : port q (s.set 0 req) (s.set 0 reply))
    (finish : RunsTo E.finish (s.set 0 reply) (s.set 0 out) (E.finishFee n)) :
    ∃ m, Block.Eval port E.success (s.set 0 (true :: req)) (s.set 0 out) m [q] ∧
      m ≤ 3 + E.finishFee n := by
  obtain ⟨m,run,fee⟩ := finish
  have pop : Executes (.op (.pop 0)) (s.set 0 (true :: req)) (s.set 0 req) 1 := by
    simpa [Op.apply,Op.cost] using Executes.op (s.set 0 (true :: req)) (.pop 0)
  exact ⟨_,.seq (.basic pop) (.seq (.call invoke) (.basic run)),by omega⟩

theorem meet_run (E : Engine deg) (R : Numbered d p G) (t : Tables.Input G)
    (hv : Window.vacant (deg+9) s) (ht : s.reg (30+deg) = (t.packet R).encode)
    (hlen : (t.packet R).encode.length ≤ n) (hp : p ≤ n)
    {a b : GeneratorCoset G} (ha : Compact p (some a)) (hb : Compact p (some b))
    {z : Option (GeneratorCoset (Source d G))} (hz : Compact (1+1*(p+(noExtra d).degree)) z)
    {q : Q} (invoke : port q (s.set 0 (packet R a b))
      (s.set 0 (tag (z.map (GeneratorCoset.project (padded R)))))) :
    ∃ m, Block.Eval port E.code
      (s.set 0 (tag (some (a.project R.action)) ++ tag (some (b.project R.action))))
      (s.set 0 (tag ((shrink R (z.map (GeneratorCoset.project (Meet.project d G)))).map
        (GeneratorCoset.project R.action)))) m [q] ∧ m ≤ E.price n := by
  obtain ⟨u,pack,price⟩ := E.pack_run hv ht hlen (source_size R ha hb hp)
  rw [Option.map_some,Option.map_some,ask_exact] at pack
  obtain ⟨v,ok,bound⟩ := E.success_run invoke (E.finish_run R t hv ht hlen hp hz)
  refine ⟨_,.seq (.basic pack) (.branch ok),?_⟩
  unfold Engine.price
  omega

end GI.RAM.First.Meet.Engine
