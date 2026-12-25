module

public import GIMachine.Window.LogSquared.Ingress
public import GIMachine.Window.LogSquared.Egress
public import Workspace.Turing.Wrap.Changed

@[expose] public section

/-!
# A single callable program on raw input bits

The wrapper reads the cells into memory, runs the compiled procedure in
its own register bank, then serializes the result at a fresh address.
-/

namespace GI.Machine.ValueEntry

open Cited

def main : Stmt := ingest ;; .call 0 1 [] ;; egress

def wrap (M : Program) : Program := ⟨main :: M.shifted 1⟩

theorem wrap_sub (M : Program) : Embeds (wrap M) M 1 :=
  Embeds.of_append (A := [main]) (B := []) (by simp [wrap])

abbrev message (v : Val) := bits v.cells

theorem size_message (v : Val) : v.size ≤ (message v).length := by
  change v.cells.length ≤ (bits v.cells).length
  generalize v.cells = l
  induction l with
  | nil => simp
  | cons x l ih => simp; omega

theorem wrapper {P : Lang.Program} {f : ℕ} {v : Val} {Q : Val → ℕ → Prop}
    (h : Lang.FunAll P f v Q) (ho : ∀ w t, Q w t → ∃ l, w = .list l) :
    ∃ fuel mem r T w t,
      run (wrap (program P f)) (Turing.rawInput (message v)) fuel = some (mem,r,T) ∧
      Q w t ∧ Turing.rawOutput mem r = message w ∧ mem r = (message w).length ∧
      T ≤ 200*((message v).length+1)^2 +
        (403 * (t + len (v.size+1) + 2)^(P.degree + 2) + 2 * len (v.size+1) + 20) +
        500*(v.size+1+w.size+1+(message w).length+1)^2 + 3 := by
  let M := program P f
  let st : State := ⟨Turing.rawInput (message v),fun _ => 0⟩
  obtain ⟨u,c,hr,hl,hc⟩ := ingest_run (p := wrap M) (st := st) v rfl
  obtain ⟨fuel,mem,r,T,run,w,t,hq,haddr,hw,_,_,hT⟩ := invoke h hl
  obtain ⟨l,rfl⟩ := ho w t hq
  obtain ⟨e,o,out,k,he,hbody,hm,hret,hk,_,_⟩ := Turing.run_spec run
  have emb := wrap_sub M
  have call := Runs.call (st := u) (r := 0) (args := []) (emb 0 e he)
    (by simpa using hbody.shift emb)
  let dst : State := ⟨out.mem,Function.update u.regs 0 o.retVal⟩
  have hd : dst.regs 0 = r := by simp [dst,hret]
  have hval : ValAt dst.mem (dst.regs 0) (.list l) := by
    rw [hd]
    exact hm.symm ▸ hw
  obtain ⟨z,j,B,hout,hbits,hlen,hj⟩ := send_run (p := wrap M) l hval
  have seq := Runs.seq_normal hr (Runs.seq_normal call hout)
  have top := exists_run_of_wp (p := wrap M) (body := main)
    (Q := fun m r T => m = z.mem ∧ r = B ∧ T = c + ((0+k+1)+j+1)+1+1)
    rfl (WP.intro seq ⟨rfl,rfl,rfl⟩)
  obtain ⟨fuel',_,_,_,hfinal,rfl,rfl,rfl⟩ := top
  refine ⟨fuel',_,_,_,_,_,hfinal,hq,hbits,hlen,?_⟩
  rw [hd,haddr] at hj
  rw [haddr] at hT
  unfold message
  rw [Lang.size_eq_length (.list l)]
  omega

end GI.Machine.ValueEntry
