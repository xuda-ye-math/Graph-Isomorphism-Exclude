module

public import GIMachine.Window.Point

@[expose] public section

/-!
# Projecting and consuming one square permutation

The loop writes the permutation in forward order. The input record
is skipped only after the last diagonal lookup, leaving its suffix
available for the next table.
-/

namespace GI.RAM.Window.Projection

variable {n : ℕ} (p : Table n)

def start := copy 7 2 4

theorem start_run (s : State) (hd : s.reg 7 = ones n) (he : clean s) :
    Executes start s (s.set 2 (ones n)) (13*n+3) := by
  have hr := copy_exec s (show 7 ≠ 2 by decide) (show 7 ≠ 4 by decide)
    (show 2 ≠ 4 by decide) he.1.1.2.2
  rwa [hd,he.1.1.1,List.append_nil,ones_length] at hr

def build := Program.seq start (writeEntries point)

theorem build_run (s : State) (w : Bits)
    (h : s.reg 0 = (Codec.permutation (n*n)).put (square n p) ++ w)
    (hd : s.reg 7 = ones n) (he : clean s) :
    RunsTo build s (s.set 1 (entries p ++ s.reg 1))
      (13*n + n*(18*n + fee n (s.reg 0).length + 11) + 5) := by
  have op := point_spec p w h hd he.1.2 he.2
  obtain ⟨t,ht,hb⟩ := writeEntries_exec op (s.set 2 (ones n))
    ((Outside.refl s).set (by decide) (by decide) _) n le_rfl
    (State.set_here ..) he.1.1.2.1 he.1.1.2.2
  rw [firstEntries_self,State.set_set,State.set_eq _ he.1.1.1,
    State.set_other _ (show 1 ≠ 2 by decide)] at ht
  exact ((start_run s hd he).seq ht).within.mono (by omega)

def write := Program.seq build (.seq start (prependUnary 2 1))

theorem write_run (s : State) (w : Bits)
    (h : s.reg 0 = (Codec.permutation (n*n)).put (square n p) ++ w)
    (hd : s.reg 7 = ones n) (he : clean s) :
    RunsTo write s (s.set 1 ((Codec.permutation n).put p ++ s.reg 1))
      (31*n + n*(18*n + fee n (s.reg 0).length + 11) + 13) := by
  have hs := start_run (s.set 1 (entries p ++ s.reg 1)) hd he
  have hw := (build_run p s w h hd he).seq
    (hs.seq (prependUnary_exec _ (show 2 ≠ 1 by decide) n (State.set_here ..))).within
  rw [State.set_set,State.set_eq _ (show (s.set 1 (entries p ++ s.reg 1)).reg 2 = []
    from he.1.1.1),State.set_other _ (show 1 ≠ 2 by decide),State.set_here,State.set_set] at hw
  rw [permutation_put,List.append_assoc]
  exact hw.mono (by omega)

def discard := Program.seq (readUnary 0 2) (skipFields 0 2)

theorem discard_run (s : State) (w : Bits)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w) (he : s.reg 2 = []) :
    RunsTo discard s (s.set 0 w) (2*(s.reg 0).length + 8*n + 4) := by
  rw [permutation_fields,tableValues,GI.RAM.fields_cons,List.append_assoc] at h
  have hc := readUnary_exec s (show 0 ≠ 2 by decide) n _ h
  rw [he,List.append_nil] at hc
  have hr := hc.seq (skipFields_exec _ (show 0 ≠ 2 by decide)
    ((List.ofFn (⇑p)).map fun x => x.val+1) w (by simp) (by simp))
  rw [State.swap_set _ (show 2 ≠ 0 by decide),State.set_set,State.set_set,
    State.set_eq _ (show (s.set 0 w).reg 2 = [] from he)] at hr
  refine hr.within.mono ?_
  rw [h,List.length_append,List.length_append,Codec.nat_length,List.length_map,List.length_ofFn]
  omega

def project := Program.seq write discard

def price (n len : ℕ) := 100*(n+1)^3 + 21*(n+1)*len

theorem project_run (s : State) (w : Bits)
    (h : s.reg 0 = (Codec.permutation (n*n)).put (square n p) ++ w)
    (hd : s.reg 7 = ones n) (he : clean s) :
    RunsTo project s ((s.set 0 w).set 1 ((Codec.permutation n).put p ++ s.reg 1))
      (price n (s.reg 0).length) := by
  have hr := (write_run p s w h hd he).seq
    (discard_run (square n p) _ w h he.1.1.1)
  rw [set_order _ (show 0 < 1 by decide),State.set_other _ (show 0 ≠ 1 by decide)] at hr
  refine hr.mono ?_
  unfold fee price
  ring_nf
  omega

end GI.RAM.Window.Projection
