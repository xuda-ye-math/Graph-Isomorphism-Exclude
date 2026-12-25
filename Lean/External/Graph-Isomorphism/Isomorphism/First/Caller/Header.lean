module

public import Isomorphism.First.Caller.Price

@[expose] public section

/-!
# Attaching the original paired columns to a projected kernel answer

The local program sees a single table packet. The retained header
crosses the ordered request trace unchanged and is used exactly once.
-/

namespace GI.Graph.FirstPlans.Frame.Kernel

open GI.RAM GI.Tables

variable {deg k : ℕ} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}

def retain (core : Block) : Block :=
  .seq (.basic First.Header.save) (.seq core (.basic (transfer 29 0)))

def project (K : Kernel deg k T) :
    ProjectedCaller (outer deg) (Alternative.Direct.inner k) T where
  code := retain K.code
  A := factor K.A K.b
  k := power K.b
  run := by
    intro d hd w h hf g hg
    obtain ⟨ys,hy,run⟩ := K.run d hd w h hf g hg
    obtain ⟨xs,rfl,hx⟩ := reorder Prod.fst hy
    refine ⟨xs,hx,?_⟩
    intro s hs _
    let bits := ((w.firstTable h hf).packet (w.firstBase h hf)).encode
    let u := s.set 0 bits
    let v := u.set 29 w.headerColumns.reverse
    have hu : u.reg 0 = First.Request.header w.body.1 ++ First.Matrix.bits w.body.1 w.body.2 :=
      (State.set_here ..).trans (w.preamble_output h hf)
    have h₂₉ : u.reg 29 = [] := hs.1 29 (.inl (by decide))
    obtain ⟨a,ha,ta⟩ := First.Header.save_run _ _ u hu (hs.1 1 (.inl (by decide)))
      (hs.1 2 (.inl (by decide))) (hs.1 3 (.inl (by decide))) (hs.1 5 (.inl (by decide))) h₂₉
    obtain ⟨b,hb,tb⟩ := run v (hold_ready hs _ _) (by simp [v,u,bits])
    obtain ⟨c,hc,tc⟩ := First.Header.reattach w.headerColumns
      ((Codec.permutation w.p).list.put (xs.map Prod.fst)) u h₂₉
    have hr := (Block.Eval.basic ha).seq (hb.seq (Block.Eval.basic hc))
    rw [List.append_nil] at hr
    change Block.Eval _ _ u (u.set 0 (projected w xs)) _ _ at hr
    rw [show u.set 0 (projected w xs) = s.set 0 (projected w xs) by simp [u]] at hr
    refine ⟨_,hr,?_⟩
    have hh : w.headerColumns.length ≤ bits.length := by
      unfold bits
      rw [(w.first_wires h hf).2,List.length_append]
      omega
    rw [← w.preamble_output h hf] at ta
    exact bound (w.first_size h hf) hh ta tb tc

end GI.Graph.FirstPlans.Frame.Kernel
