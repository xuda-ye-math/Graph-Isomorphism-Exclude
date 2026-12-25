module

public import Isomorphism.First.Alternative.Promotion.Move

@[expose] public section

/-!
# Building the frame table from a plain partition vector

The count and owner vector stay available for both passes. The
kernel list is the only changing input. A promoted cover has an
empty denominator, so the second list is generated locally.
-/

namespace GI.RAM.FrameTable.Promotion

variable {n m : ℕ} (o : Fin n → Fin m) (ps : List (Window.Table n))

def parts : Program :=
  .seq (copy 20 0 4) (.seq (readUnary 0 17)
    (.seq (copy 17 15 4) (.seq (copy 0 8 4) (.seq (readUnary 0 11) (clear 0)))))

def initialized (s : State) :=
  (((s.set 8 (owners o)).set 11 (ones n)).set 15 (ones m)).set 17 (ones m)

theorem parts_run (s : State) (h : s.reg 20 = key o)
    (h₀ : s.reg 0 = []) (h₄ : s.reg 4 = []) (h₈ : s.reg 8 = []) (h₁₁ : s.reg 11 = [])
    (h₁₅ : s.reg 15 = []) (h₁₇ : s.reg 17 = []) :
    RunsTo parts s (initialized o s) (50*(key o).length+26) := by
  have hm := copy_exec s (show 20 ≠ 0 by decide) (show 20 ≠ 4 by decide) (by decide) h₄
  rw [h,h₀,List.append_nil] at hm
  have ha := readUnary_exec (s.set 0 (key o)) (show 0 ≠ 17 by decide) m (owners o) rfl
  rw [State.set_set,State.set_other _ (show 17 ≠ 0 by decide),h₁₇,List.append_nil] at ha
  let t := (s.set 0 (owners o)).set 17 (ones m)
  have hb := copy_exec t (show 17 ≠ 15 by decide) (show 17 ≠ 4 by decide) (by decide) h₄
  rw [show t.reg 17 = ones m from rfl,show t.reg 15 = [] from h₁₅,List.append_nil,ones_length] at hb
  let u := t.set 15 (ones m)
  have hc := copy_exec u (show 0 ≠ 8 by decide) (show 0 ≠ 4 by decide) (by decide) h₄
  rw [show u.reg 0 = owners o from rfl,show u.reg 8 = [] from h₈,List.append_nil] at hc
  let v := u.set 8 (owners o)
  let w := fields (List.ofFn fun z => (o z).val)
  have hd := readUnary_exec v (show 0 ≠ 11 by decide) n w rfl
  rw [show v.reg 11 = [] from h₁₁,List.append_nil] at hd
  have he := hm.seq (ha.seq (hb.seq (hc.seq (hd.seq (clear_exec _ 0 w rfl)))))
  simp (disch := decide) only [v,u,t,Window.set_order,State.set_set,State.set_eq _ h₀] at he
  have ho : (owners o).length = n+1+w.length := by
    rw [owners,fields_cons,List.length_append,Codec.nat_length]
  have hk : (key o).length = m+1+(owners o).length := by
    rw [key,List.length_append,Codec.nat_length]
  exact he.within.mono (by omega)

def setup := Program.seq install parts

theorem setup_run (s : State) (hs : Free s) (h : s.reg 20 = key o) :
    RunsTo setup (s.set 0 (list ps)) (loaded o ps [] s)
      (10*(list ps).length+50*(key o).length+32) := by
  have he := (install_run s ps hs).seq (parts_run o _ h (hs 0 (by decide)) (hs 4 (by decide))
    (hs 8 (by decide)) (hs 11 (by decide)) (hs 15 (by decide)) (hs 17 (by decide)))
  rw [initialized,State.swap_set _ (show 16 ≠ 8 by decide),
    State.swap_set _ (show 16 ≠ 11 by decide),State.swap_set _ (show 16 ≠ 15 by decide)] at he
  rw [loaded,State.set_eq _ (hs 0 (by decide))]
  exact he.mono (by omega)

def assemble := Program.seq setup (.seq FrameTable.scan (.seq deliver erase))

variable (l : Fin m → Column n) (hg : ∀ a, Represents o a ps [] (l a))
include hg

theorem assemble_run (s : State) (hs : Free s) (h : s.reg 20 = key o) :
    RunsTo assemble (s.set 0 (list ps)) (s.set 1 (vector l)) (800*(input o ps []).length^4) := by
  have hp := setup_run o ps s hs h
  have hb := loaded_bank o ps [] s hs.ready
  have hc := FrameTable.scan_run l m le_rfl hb (State.set_here ..) hg
  rw [show (loaded o ps [] s).reg 19 = [] from hs 19 (by decide),List.append_nil] at hc
  let t := ((loaded o ps [] s).set 17 []).set 19 (firstWords l m le_rfl)
  have he := deliver_run l t (hs 1 (by decide)) (by simp [t,loaded]) (hs 18 (by decide))
    (State.set_here ..)
  have hf := erase_run (((t.set 1 (vector l)).set 15 []).set 19 [])
    (owners o) (ones n) (packet ps []) (by simp [t,loaded]) (by simp [t,loaded])
    (by simp [t,loaded])
  have hr := hp.seq (hc.seq (he.seq hf))
  rw [ones_length,cleaned o ps [] l s hs.ready,State.set_eq _ (hs 0 (by decide))] at hr
  have hprep : 10*(list ps).length + 50*(key o).length + 32 ≤ 80*(input o ps []).length := by
    rw [input_size,key,packet,list,List.length_append,List.length_append,Codec.nat_length]
    omega
  apply hr.mono
  have := runtime hb.domain hb.slots hb.width hb.length (words_length l hb hg)
  omega

end GI.RAM.FrameTable.Promotion
