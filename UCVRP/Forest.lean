import UCVRP.Split
noncomputable section
namespace UC.Space
open List
variable {ι : Type*} (G : Space ι)
lemma shortcut {p q : List ι} (v : ι) (h : p.Sublist q) :
    G.walk v p ≤ G.walk v q := by
  induction h generalizing v with
  | slnil => exact le_rfl
  | cons i h ih => rw [walk.eq_2 G v i]; exact (G.reach v i _).trans (add_le_add_left (ih i) _)
  | cons₂ i h ih => rw [walk,walk]; exact add_le_add_left (ih i) _

/-- A component after removing the depot. Its marker is v, and D includes the
first depot edge. Vertex occurrences represent distinct copies. Start with
the unique spine from the marker to the first depot. Grow off-spine edges by
leaf insertion. The list records the resulting shortcut traversal order. -/
inductive Wing (v : ι) : List ι → ℝ → Prop
| path (l) : Wing v l (G.walk v l)
| leaf {l p q : List ι} {x : ι} (y : ι) {D : ℝ} :
    Wing v l D → v::l=p++x::q →
    Wing v ((p++x::y::q).tail) (D+G.c x y)
private lemma insertBound (x y : ι) (p q : List ι) (v : ι) :
    G.walk v (p++x::y::q) ≤ G.walk v (p++x::q)+2*G.c x y := by
  induction p generalizing v with
  | nil =>
    simp only [nil_append,walk]
    linarith [G.reach y x q,G.sym x y]
  | cons i t ih =>
    simp only [cons_append,walk.eq_2 G v i]
    linarith [ih i]
variable {G}
lemma Wing.bound {v : ι} {l : List ι} {D : ℝ} (w : G.Wing v l D) :
    G.walk v l ≤ 2*D-G.c v G.o := by
  induction w with
  | path l => linarith [G.shortest v l]
  | @leaf l p q x y D t eq ih =>
    have e := G.insertBound x y p q v
    rw [← eq,walk.eq_2 G v v,G.refl,zero_add] at e
    have h : p++x::y::q = v::(p++x::y::q).tail := by
      cases p with
      | nil => simp only [nil_append,cons.injEq] at eq; simp [eq.1]
      | cons i p => simp only [cons_append,cons.injEq] at eq; simp [eq.1]
    rw [h,walk.eq_2 G v v,G.refl,zero_add] at e
    linarith

/-- A paired-forest basis in decomposed form. The two registers are the
retained and the discarded copies. Complete bases require both registers
to be permutations of the full customer list. -/
inductive Basis (G : Space ι) (L : ι → ℝ) : List ι → List ι → ℝ → Prop
| empty : Basis G L [] [] 0
| block {v : ι} {l r i j t u : List ι} {D F : ℝ} :
    G.Wing v l D → G.Wing v r F → i.Sublist l → j.Sublist r →
    Perm l (i++t) → Perm r (j++u) →
    Basis G L (v::(i++j)) (v::(t++u)) (2*(D+F)-L v)
| join {p q i j : List ι} {A B : ℝ} : Basis G L p i A → Basis G L q j B →
    Basis G L (p++q) (i++j) (A+B)
| order {p q i j : List ι} {A : ℝ} : Basis G L p i A → Perm p q → Perm i j →
    Basis G L q j A

/-- A family of tours. Its index is the sum of C_Z - L_v + h_v. -/
inductive Marked (G : Space ι) (L : ι → ℝ) : List ι → ℝ → Prop
| empty : Marked G L [] 0
| tour (v : ι) (p q : List ι) :
    Marked G L (v::(p++q)) (G.walk v p+G.walk v q-L v+G.h v)
| join {p q : List ι} {A B : ℝ} : Marked G L p A → Marked G L q B →
    Marked G L (p++q) (A+B)
| order {p q : List ι} {A : ℝ} : Marked G L p A → Perm p q → Marked G L q A
variable {L : ι → ℝ} {I J : List ι} {W : ℝ}
lemma Basis.extract (t : G.Basis L I J W) : ∃ C, G.Marked L I C ∧ C ≤ W := by
  induction t with
  | empty => exact ⟨_,.empty,le_rfl⟩
  | @block v l r i j t u D F a b e f _ _ =>
    refine ⟨_,.tour v i j,?_⟩
    unfold h
    linarith [G.shortcut v e,G.shortcut v f,a.bound,b.bound,G.sym v G.o]
  | join _ _ i j =>
    obtain ⟨_,a,k⟩ := i
    obtain ⟨_,b,w⟩ := j
    exact ⟨_,a.join b,add_le_add k w⟩
  | order _ p _ ih =>
    obtain ⟨_,a,k⟩ := ih
    exact ⟨_,a.order p,k⟩

def twice : List ι → List ι
| [] => []
| x::p => x::x::twice p
lemma dup (G : Space ι) (v : ι) (p : List ι) :
    G.walk v (twice p) = G.walk v p ∧ p.Sublist (twice p) ∧ Perm (twice p) (p++p) := by
  induction p generalizing v with
  | nil => exact ⟨rfl,Sublist.refl _,Perm.refl _⟩
  | cons x p ih =>
    obtain ⟨w,h,u⟩ := ih x
    rw [twice]
    refine ⟨by simp only [walk,G.refl,w,zero_add], (h.cons x).cons₂ x,?_⟩
    apply Perm.cons
    exact (u.cons x).trans perm_middle.symm

lemma bid (G : Space ι) (L : ι → ℝ) (p : List ι) (v : ι) (hv : v ∈ p) :
    G.Basis L p p (2*G.cost p-L v) := by
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp hv
  obtain ⟨a,b,c⟩ := G.dup v l.reverse
  obtain ⟨e,f,g⟩ := G.dup v r
  have perm : Perm (v::(l.reverse++r)) (l++v::r) :=
    (((reverse_perm l).append_right r).cons v).trans perm_middle.symm
  have w := (Basis.block (G:=G) (L:=L) (Wing.path (twice l.reverse))
    (Wing.path (twice r)) b f c g).order perm perm
  rw [a,e] at w
  have he := G.double v l.reverse r
  rw [reverse_reverse] at he
  rw [he]; exact w

lemma Marked.split {d : ι → ℝ} (t : G.Marked L I W) (hd : demand d)
    {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 1/2)
    (pay : ∀ i, L i-G.h i ≤ bonus u (d i)*G.h i) :
    G.Sol d I (W+tot (G.charge d u) I) := by
  induction t with
  | empty => rw [tnil,add_zero]; exact solNil
  | tour v l r => exact (G.lemma2 hd hu h v l r).mono (by linarith [pay v])
  | join _ _ i j => exact (i.pair j).mono (by rw [tapp]; linarith)
  | order _ p ih => rw [← tperm _ p]; exact ih.reorder p
lemma Basis.serve {d : ι → ℝ} (t : G.Basis L I J W) (hd : demand d)
    {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 1/2)
    (pay : ∀ i, L i-G.h i ≤ bonus u (d i)*G.h i) :
    G.Sol d I (W+tot (G.charge d u) I) := by
  obtain ⟨C,p,q⟩ := t.extract
  exact (p.split hd hu h pay).mono (by linarith)
end UC.Space
