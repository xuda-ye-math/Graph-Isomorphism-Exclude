module

public import GIMachine.First.Quartic.Projection.Inflation.Walk.Engine

@[expose] public section

/-!
# Loading one queued row

The first two bits select a local comparison. The remaining fields
are copied from the row and the two saved registers. The queue can
then be advanced without reading the new comparison packet.
-/

namespace GI.RAM.QuarticProjection.Inflation.Walk

open Formula GI.RAM.Quartic.Aligned.Common

structure Task where
  x : Bits
  header : Bits
  lower : Bits
  upper : Bits
  z : Bits
  rest : Bits
  width : header.length = 2

namespace Task

def row (a : Task) := a.header ++ (Driver.frame a.lower ++ a.upper)
def todo (a : Task) := Driver.frame a.row ++ a.rest
def wire (a : Task) := a.header ++
  (Driver.frame a.x ++ (Driver.frame a.lower ++ (Driver.frame a.upper ++ a.z)))

def ports : Context Task := ⟨Option Bool,fun
  | none => todo
  | some false => x
  | some true => z⟩

def addr (k : ℕ) : Option Bool → ℕ
  | none => queue k
  | some false => saved k
  | some true => 0

theorem write : Word ports wire := by
  have h : Word ports todo := Word.input ports none
  have x : Word ports Task.x := Word.input ports (some false)
  have z : Word ports Task.z := Word.input ports (some true)
  have row : Word ports Task.row := (Fields.split (w := Task.row) (tail := Task.rest) h).1
  have rest : Word ports (fun a => Driver.frame a.lower ++ a.upper) := by
    apply (row.drop (Num.const _ 2)).congr
    intro a
    rw [Task.row,← a.width,List.drop_left]
  have p : Word ports Task.header :=
    (First.Restrict.before_word row rest).congr (fun _ => First.Restrict.before_append _ _)
  obtain ⟨l,u⟩ := Fields.split rest
  exact p.append ((Fields.frame_word x).append ((Fields.frame_word l).append
    ((Fields.frame_word u).append z)))

end Task

structure Next (k : ℕ) where
  code : Program
  cost : ℕ → ℕ
  poly : Poly cost
  run : ∀ (s : State) (a : Task) (n : ℕ), ready k s →
    a.x.length ≤ n → a.todo.length ≤ n → a.z.length ≤ n →
    RunsTo code (active k s a.x a.todo a.z) (active k s a.x a.rest a.wire) (cost n)

theorem loading (k : ℕ) : Nonempty (Next k) := by
  obtain ⟨p,c,hc,r⟩ := Task.write.assign (Task.addr k) (dst := 0) (base := scratch k)
    (by rintro (_|(_|_)) <;> simp [Task.addr,saved,queue,scratch])
    (by unfold scratch; omega)
  let ctx : Context Task := ⟨Unit,fun _ => Task.todo⟩
  have skip : Word ctx Task.rest :=
    (Fields.split (w := Task.row) (tail := Task.rest) (Word.input ctx ())).2
  obtain ⟨q,d,hd,u⟩ := skip.assign (fun _ => queue k) (dst := queue k) (base := scratch k)
    (by intro; unfold queue scratch; omega) (by unfold queue scratch; omega)
  refine ⟨⟨.seq p q,_,((Poly.const 1).add hc).add hd,?_⟩⟩
  intro s a n hr hx hw hz
  have h₀ := r (active k s a.x a.todo a.z) a n
    (by
      rintro (_|(_|_))
      · exact rows ..
      · exact hold ..
      · exact State.set_here ..)
    (by
      rintro (_|(_|_))
      · exact hw
      · exact hx
      · exact hz) hz (available hr _ _ _)
  rw [reply_set] at h₀
  have h₁ := u (active k s a.x a.todo a.wire) a n (fun _ => rows ..)
    (fun _ => hw) (by rw [rows]; exact hw) (available hr _ _ _)
  rw [row_set] at h₁
  exact h₀.seq h₁

end GI.RAM.QuarticProjection.Inflation.Walk
