module

public import GIMachine.Quartic.Binary.Euclid
public import GIMachine.Quartic.Binary.Group
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Wire format for the extended Euclidean iteration

Two binary remainders and two group elements occupy a single framed
register. The first remainder never grows. The second is either the
original second argument or an earlier first remainder.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula GI.RAM.Quartic GI.RAM.Quartic.Binary.Euclid

variable {α : Type} {Γ : Context α} {H : α → Type} [∀ a, Group (H a)]
    {encode : ∀ a, H a → Bits}

theorem Inversion.weaken (inv : Inversion Γ H encode) {β : Type} {Δ : Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : Inversion Δ (fun b => H (e b))
      (fun b => encode (e b)) := by
  intro γ Θ f next
  exact inv (e := e ∘ f) ⟨next.port ∘ inc.port,
    fun i c => (next.value _ c).trans (inc.value i _)⟩

def rowWord {G : Type} (put : G → Bits) (s : Row G) :=
  Labels.pair (Binary.code s.m) (Labels.pair (Binary.code s.n) (Labels.pair (put s.x) (put s.y)))

omit [∀ a, Group (H a)] in
theorem row_read (s : ∀ a, Row (H a)) (hs : Word Γ (fun a => rowWord (encode a) (s a))) :
    Word Γ (fun a => Binary.code (s a).m) ∧ Word Γ (fun a => Binary.code (s a).n) ∧
    Word Γ (fun a => encode a (s a).x) ∧ Word Γ (fun a => encode a (s a).y) := by
  unfold rowWord at hs
  obtain ⟨m,h⟩ := Labels.readPair hs
  obtain ⟨n,h⟩ := Labels.readPair h
  exact ⟨m,n,Labels.readPair h⟩

theorem Data.row_step (D : Data Γ H encode) (inv : Inversion Γ H encode)
    (s : ∀ a, Row (H a)) (hs : Word Γ (fun a => rowWord (encode a) (s a))) :
    Word Γ (fun a => rowWord (encode a) (Binary.Euclid.step (s a))) := by
  obtain ⟨hm,hn,hx,hy⟩ := row_read s hs
  have pow := D.powerBinary (fun a => (s a).x) hx (Binary.div hn hm)
  have neg := inv (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    (fun a => (s a).x ^ ((s a).n / (s a).m)) pow
  have next := D.product (fun a => (s a).y)
    (fun a => ((s a).x ^ ((s a).n / (s a).m))⁻¹) hy neg
  have out := Labels.writePair (Binary.mod hn hm)
    (Labels.writePair hm (Labels.writePair next hx))
  apply (hm.iteEmpty hs out).congr
  intro a
  simp only [Binary.empty,Binary.Euclid.step]
  split
  · rfl
  · simp only [rowWord,div_eq_mul_inv]

theorem Data.row_run (D : Data Γ H encode) (inv : Inversion Γ H encode)
    (s : ∀ a, Row (H a)) (hs : Word Γ (fun a => rowWord (encode a) (s a)))
    {N : α → ℕ} (hN : Num Γ N) :
    Word Γ (fun a => rowWord (encode a) (Binary.Euclid.step^[N a] (s a))) := by
  let v := fun a i => rowWord (encode a) (Binary.Euclid.step^[i] (s a))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨B,hB,sz⟩ := D.size
  obtain ⟨hm,hn,_⟩ := row_read s hs
  have budget := (((Binary.width hm).add (Binary.width hn)).mul (Num.const Γ 4)).add
    ((hB.mul (Num.const Γ 3)).add (Num.const Γ 3))
  refine Word.iterate (v := v) hs hN ?_ budget ?_
  · have prev : Word Δ (fun z => v z.1 z.2) := Word.input Δ none
    apply ((D.weaken inc).row_step (inv.weaken inc)
      (fun z => Binary.Euclid.step^[z.2] (s z.1)) prev).congr
    intro z
    unfold v
    rw [Function.iterate_succ_apply']
  · intro a i _
    have b := Binary.Euclid.bounds (s a) i
    have hx := sz a (Binary.Euclid.step^[i] (s a)).x
    have hy := sz a (Binary.Euclid.step^[i] (s a)).y
    simp only [v,rowWord,Labels.pair_length,Binary.length]
    omega

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
