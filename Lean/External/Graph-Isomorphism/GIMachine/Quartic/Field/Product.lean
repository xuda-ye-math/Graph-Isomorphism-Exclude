module

public import GIMachine.Quartic.Field.Sum
public import GIMachine.Quartic.Field.Wire

@[expose] public section

/-!
# Matrix products on visible coordinate lists

Contraction runs over positions of the inner list. A repeated coordinate
therefore contributes once per occurrence. No inverse coordinate map or
linear independence hypothesis is used by the product program.
-/

namespace GI.RAM.Quartic.Coeff

open Formula

section

variable {p : ℕ} {I J K : Type} (cs : List J)

def inner (v w : J → ZMod p) := ∑ j : Fin cs.length, v (cs.get j) * w (cs.get j)

def mv (f : I → J → ZMod p) (w : J → ZMod p) (i : I) := inner cs (f i) w

def vm (v : J → ZMod p) (g : J → K → ZMod p) (k : K) := inner cs v (fun j => g j k)

def mm (f : I → J → ZMod p) (g : J → K → ZMod p) (i : I) := vm cs (f i) g

end

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {I J K : α → Type} {xs : ∀ a, List (I a)} {cs : ∀ a, List (J a)}
    {ds : ∀ a, List (K a)} {f : ∀ a, I a → J a → ZMod (p a)}
    {g : ∀ a, J a → K a → ZMod (p a)} {v w : ∀ a, J a → ZMod (p a)}

theorem inner_product (hp : Num Γ p)
    (hv : Word Γ (fun a => vector (cs a) (v a)))
    (hw : Word Γ (fun a => vector (cs a) (w a))) :
    Coeff Γ (fun a => inner (cs a) (v a) (w a)) := by
  let n := fun a => (cs a).length
  have hj := Num.finIndex Γ n
  exact dot hp (width hv)
    (x := fun a j => v a ((cs a).get j)) (y := fun a j => w a ((cs a).get j))
    (get (hv.liftFin n) (j := Sigma.snd) hj) (get (hw.liftFin n) (j := Sigma.snd) hj)

theorem mul_vector (hp : Num Γ p)
    (hf : Word Γ (fun a => matrix (xs a) (cs a) (f a)))
    (hw : Word Γ (fun a => vector (cs a) (w a))) :
    Word Γ (fun a => vector (xs a) (mv (cs a) (f a) (w a))) := by
  let m := fun a => (xs a).length
  have hr := row ((width hw).liftFin m) (hf.liftFin m) (i := Sigma.snd) (Num.finIndex Γ m)
  apply write_vector (rows hf)
  exact inner_product (hp.liftFin m) hr (hw.liftFin m)

omit [∀ a, Fact (p a).Prime] in
theorem column (hd : Num Γ (fun a => (ds a).length))
    (hg : Word Γ (fun a => matrix (cs a) (ds a) (g a)))
    {k : ∀ a, Fin (ds a).length} (hk : Num Γ (fun a => (k a).val)) :
    Word Γ (fun a => vector (cs a) fun j => g a j ((ds a).get (k a))) := by
  let n := fun a => (cs a).length
  apply write_vector (rows hg)
  exact entry (hd.liftFin n) (hg.liftFin n) (i := Sigma.snd) (j := fun z => k z.1)
    (Num.finIndex Γ n) (hk.liftFin n)

omit [∀ a, Fact (p a).Prime] in
theorem transpose (hd : Num Γ (fun a => (ds a).length))
    (hg : Word Γ (fun a => matrix (cs a) (ds a) (g a))) :
    Word Γ (fun a => matrix (ds a) (cs a) fun k j => g a j k) := by
  let n := fun a => (ds a).length
  apply write_matrix hd
  exact column (hd.liftFin n) (hg.liftFin n) (k := Sigma.snd) (Num.finIndex Γ n)

theorem vector_mul (hp : Num Γ p) (hd : Num Γ (fun a => (ds a).length))
    (hv : Word Γ (fun a => vector (cs a) (v a)))
    (hg : Word Γ (fun a => matrix (cs a) (ds a) (g a))) :
    Word Γ (fun a => vector (ds a) (vm (cs a) (v a) (g a))) := by
  let n := fun a => (ds a).length
  have h := column (hd.liftFin n) (hg.liftFin n) (k := Sigma.snd) (Num.finIndex Γ n)
  apply write_vector hd
  exact inner_product (hp.liftFin n) (hv.liftFin n) h

theorem mul_matrix (hp : Num Γ p) (hc : Num Γ (fun a => (cs a).length))
    (hd : Num Γ (fun a => (ds a).length))
    (hf : Word Γ (fun a => matrix (xs a) (cs a) (f a)))
    (hg : Word Γ (fun a => matrix (cs a) (ds a) (g a))) :
    Word Γ (fun a => matrix (xs a) (ds a) (mm (cs a) (f a) (g a))) := by
  let m := fun a => (xs a).length
  have hr := row (hc.liftFin m) (hf.liftFin m) (i := Sigma.snd) (Num.finIndex Γ m)
  apply write_matrix (rows hf)
  exact vector_mul (hp.liftFin m) (hd.liftFin m) hr (hg.liftFin m)

end GI.RAM.Quartic.Coeff
