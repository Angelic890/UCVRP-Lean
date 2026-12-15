import UCVRP.Prices
noncomputable section
namespace UC
/-- Finite open-cell partitions. The last index is the exact area. -/
inductive Tile (P : ℝ → ℝ → Prop) : ℝ → ℝ → ℝ → Prop
| flat {l r c} (lr : l ≤ r) (ok : ∀ x : ℝ, l < x → x < r → P x c) :
    Tile P l r (c*(r-l))
| glue {l m r A B} : Tile P l m A → Tile P m r B → Tile P l r (A+B)
namespace Tile
variable {P Q : ℝ → ℝ → Prop} {l r A B u : ℝ}
lemma ord (p : Tile P l r A) : l ≤ r := by
  induction p with
  | flat h _ => exact h
  | glue _ _ h k => exact h.trans k
lemma nil (P : ℝ → ℝ → Prop) (l : ℝ) : Tile P l l 0 := by
  simpa using (flat (P:=P) (l:=l) (r:=l) (c:=0) le_rfl (by intros; linarith))
lemma cut (p : Tile P l r A) (h : l ≤ u) (k : u ≤ r) :
    ∃ a b, Tile P l u a ∧ Tile P u r b ∧ A=a+b := by
  induction p with
  | @flat l r c _ ok =>
    exact ⟨_,_,flat (c:=c) h (fun x i j => ok x i (j.trans_le k)),
      flat k (fun x i j => ok x (h.trans_lt i) j), by ring⟩
  | @glue l m r a b f g ih ik =>
    rcases le_total u m with e|e
    · obtain ⟨i,j,p,q,w⟩ := ih h e
      exact ⟨_,_,p,q.glue g,by linarith⟩
    · obtain ⟨i,j,p,q,w⟩ := ik e k
      exact ⟨_,_,f.glue p,q,by linarith⟩
lemma shift (p : Tile P l r A) (t C : ℝ)
    (f : ∀ x e, l < x → x < r → P x e → Q (x+t) (e+C)) :
    Tile Q (l+t) (r+t) (A+C*(r-l)) := by
  induction p with
  | @flat l r c h ok =>
    rw [show c*(r-l)+C*(r-l)=(c+C)*(r+t-(l+t)) by ring]
    apply flat (by linarith)
    intro x h1 h2
    simpa using f (x-t) c (by linarith) (by linarith) (ok _ (by linarith) (by linarith))
  | @glue l m r a b p q ih ik =>
    rw [show a+b+C*(r-l)=(a+C*(m-l))+(b+C*(r-m)) by ring]
    exact glue (ih fun x e i j => f x e i (j.trans_le q.ord))
      (ik fun x e i j => f x e (p.ord.trans_lt i) j)
lemma flip (p : Tile P l r A) (t : ℝ) :
    Tile (fun x e => P (t-x) e) (t-r) (t-l) A := by
  induction p with
  | @flat l r c h ok =>
    rw [show c*(r-l)=c*(t-l-(t-r)) by ring]
    exact flat (by linarith) (fun x i j => ok _ (by linarith) (by linarith))
  | glue _ _ ih ik => rw [add_comm]; exact glue ik ih
lemma strict (p : Tile P l r A) (h : l < r) (c : ℝ)
    (f : ∀ x e, l < x → x < r → P x e → c < e) : c*(r-l)<A := by
  induction p with
  | @flat l r v _ ok =>
    exact mul_lt_mul_of_pos_right
      (f ((l+r)/2) v (by linarith) (by linarith) (ok _ (by linarith) (by linarith))) (by linarith)
  | @glue l m r a b p q ih ik =>
    have zero : ∀ {l r a}, Tile P l r a → l = r → a=0 := by
      intro l r a t
      induction t with
      | flat _ _ => intro he; simp [he]
      | glue i j i1 i2 =>
        intro he
        rw [i1 (by linarith [i.ord,j.ord]),i2 (by linarith [i.ord,j.ord]),add_zero]
    rcases p.ord.eq_or_lt with e|e
    · subst m; rw [zero p rfl,zero_add]; exact ik h f
    rcases q.ord.eq_or_lt with d|d
    · subst r; rw [zero q rfl,add_zero]; exact ih h f
    linarith [ih e (fun x v i j => f x v i (j.trans d)), ik d (fun x v i j => f x v (e.trans i) j)]
lemma deg (p : Tile P l r A) (e : l = r) : A=0 := by
  induction p with
  | flat _ _ => simp [e]
  | glue i j i1 i2 =>
    rw [i1 (by linarith [i.ord,j.ord]),i2 (by linarith [i.ord,j.ord]),add_zero]
lemma both (p : Tile P l r A) (q : Tile Q l r B) (h : l < r) (c : ℝ)
    (f : ∀ x e v, l < x → x < r → P x e → Q x v → c < e+v) :
    c*(r-l)<A+B := by
  induction p generalizing B with
  | @flat l r u _ ok =>
    linarith [q.strict h (c-u) (fun x e i j o => by linarith [f x u e i j (ok x i j) o])]
  | @glue l m r a b p w ih ik =>
    obtain ⟨i,j,d,t,k⟩ := q.cut p.ord w.ord
    rcases p.ord.eq_or_lt with e|e
    · subst m; linarith [p.deg rfl,d.deg rfl,ik t h f]
    rcases w.ord.eq_or_lt with y|y
    · subst r; linarith [w.deg rfl,t.deg rfl,ih d h f]
    linarith [ih d e (fun x z v a1 b1 => f x z v a1 (b1.trans y)),
      ik t y (fun x z v a1 b1 => f x z v (e.trans a1) b1)]
end Tile
end UC
