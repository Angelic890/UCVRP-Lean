import UCVRP.Minimum

noncomputable section
namespace UC.Space
open List
variable {ι : Type*} {G : Space ι} {L : ι → ℝ} {I J M E : List ι} {W : ℝ}

/-- A forest before any shortcut decisions. The first list consists of
selected marker lines, the second of all other vertex occurrences. -/
inductive Forest (G : Space ι) (L : ι → ℝ) : List ι → List ι → ℝ → Prop
| empty : Forest G L [] [] 0
| block {v : ι} {l r : List ι} {D F : ℝ} :
    G.Wing v l D → G.Wing v r F →
    Forest G L [v] (l++r) (2*(D+F)-L v)
| join {p q i j : List ι} {A B : ℝ} : Forest G L p i A → Forest G L q j B →
    Forest G L (p++q) (i++j) (A+B)

def Cover (G : Space ι) (L : ι → ℝ) (I : List ι) (W : ℝ) :=
  ∃ M E U, G.Forest L M E W ∧ I.Perm (M++U) ∧ E.Perm (U++U)

private lemma shuffle (a b c d : List ι) :
    Perm ((a++b)++(c++d)) ((a++c)++(b++d)) := by
  simp only [append_assoc]
  exact (perm_append_comm_assoc b c d).append_left a

lemma Forest.keep (f : G.Forest L M E W) {P : List ι} (k : P.Sublist E) :
    ∃ D, Perm E (P++D) ∧ G.Basis L (M++P) (M++D) W := by
  induction f generalizing P with
  | empty =>
    obtain rfl := sublist_nil.mp k
    exact ⟨[],.refl _,.empty⟩
  | @block v l r d e a b =>
    obtain ⟨i,j,rfl,u,w⟩ := sublist_append_iff.mp k
    obtain ⟨s,t⟩ := u.exists_perm_append
    obtain ⟨p,q⟩ := w.exists_perm_append
    exact ⟨s++p,(t.append q).trans (shuffle ..),Basis.block (i:=i) (j:=j) (t:=s) (u:=p) a b u w t q⟩
  | join _ _ a b =>
    obtain ⟨i,j,rfl,u,w⟩ := sublist_append_iff.mp k
    obtain ⟨s,t,h⟩ := a u
    obtain ⟨p,q,g⟩ := b w
    exact ⟨s++p,(t.append q).trans (shuffle ..),(h.join g).order (shuffle ..) (shuffle ..)⟩

theorem Cover.select (c : G.Cover L I W) : G.Basis L I I W := by
  obtain ⟨M,E,U,f,i,e⟩ := c
  obtain ⟨P,pu,pe⟩ := e.subperm_left.mpr (sublist_append_left U U).subperm
  obtain ⟨D,k,h⟩ := f.keep pe
  have du := (perm_append_left_iff U).mp
    ((pu.symm.append_right D).trans (k.symm.trans e))
  exact h.order ((pu.append_left M).trans i.symm) ((du.append_left M).trans i.symm)

lemma Basis.forget (c : G.Basis L I J W) :
    ∃ M E U V, G.Forest L M E W ∧ I.Perm (M++U) ∧ J.Perm (M++V) ∧ E.Perm (U++V) := by
  induction c with
  | empty => exact ⟨[],[],[],[],.empty,.refl _,.refl _,.refl _⟩
  | @block v l r i j t u _ _ a b _ _ x y =>
    exact ⟨[v],l++r,i++j,t++u,.block a b,.refl _,.refl _,(x.append y).trans (shuffle ..)⟩
  | join _ _ a b =>
    obtain ⟨m,e,u,v,f,x,y,z⟩ := a
    obtain ⟨n,d,s,t,g,i,j,k⟩ := b
    exact ⟨m++n,e++d,u++s,v++t,f.join g,(x.append i).trans (shuffle ..),
      (y.append j).trans (shuffle ..),(z.append k).trans (shuffle ..)⟩
  | order _ k l a =>
    obtain ⟨m,e,u,v,f,x,y,z⟩ := a
    exact ⟨m,e,u,v,f,k.symm.trans x,l.symm.trans y,z⟩

theorem cover_iff : G.Cover L I W ↔ G.Basis L I I W := by
  refine ⟨Cover.select,fun h => ?_⟩
  obtain ⟨m,e,u,v,f,x,y,z⟩ := h.forget
  have vu := (perm_append_left_iff m).mp (y.symm.trans x)
  exact ⟨m,e,u,f,x,z.trans (vu.append_left _)⟩

theorem lemma3_cover [Finite ι] (G : Space ι) (L : ι → ℝ) (I : List ι) :
    ∃ W C, G.Cover L I W ∧ (∀ D, G.Cover L I D → W ≤ D) ∧
      G.Marked L I C ∧ C ≤ W ∧ ∀ R, G.Ref L I R → W ≤ R := by
  obtain ⟨w,c,⟨h,t⟩,u,v,k⟩ := G.lemma3 L I
  exact ⟨w,c,cover_iff.mpr h,fun d g => t d g.select,u,v,k⟩

end UC.Space
