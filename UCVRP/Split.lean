import UCVRP.Arms
noncomputable section
namespace UC
open List
set_option maxHeartbeats 1200000
lemma reflectCells {P Q : ℝ → ℝ → Prop} {t a A B c e : ℝ}
    (tp : 0 < t) (ha : 0 ≤ a) (at' : a ≤ t)
    (p : Tile P 0 t A) (q : Tile Q 0 t B) (budget : A+B+e*(t-a) ≤ c*t) :
    (∃ x i j, 0 < x ∧ x < a ∧ P x i ∧ Q (a-x) j ∧ i+j ≤ c) ∨
    (∃ x i j, a < x ∧ x < t ∧ P x i ∧ Q (t+a-x) j ∧ i+j+e ≤ c) := by
  by_contra! bad
  obtain ⟨l,r,u,v,h⟩ := p.cut ha at'
  obtain ⟨k,m,f,g,w⟩ := q.cut ha at'
  have f' := f.flip a
  have g' := g.flip (t+a)
  rw [sub_self,sub_zero] at f'
  rw [show t+a-t=a by ring,show t+a-a=t by ring] at g'
  have left (x : 0 < a) : c*(a-0) < l+k :=
    u.both f' x c (fun y i j yl yh pi qj => bad.1 y i j yl yh pi qj)
  have right (x : a < t) : (c-e)*(t-a) < r+m :=
    v.both g' x (c-e) (fun y i j yl yh pi qj => by linarith [bad.2 y i j yl yh pi qj])
  rcases ha.eq_or_lt with e1|e1
  · subst a
    linarith [u.deg rfl,f.deg rfl,right tp]
  rcases at'.eq_or_lt with e2|e2
  · subst a
    linarith [v.deg rfl,g.deg rfl,left e1]
  linarith [left e1,right e2]

lemma choiceOfCut {d u : ℝ} (_hd : 0 ≤ d) (du : d ≤ 1) (hu : 0 ≤ u) (h : u ≤ 1/2) :
    ∃ a j : ℝ, 0 ≤ a ∧ a ≤ 1-u ∧ a+d ≤ 1 ∧
     (j=2 ∨ (a ≤ u ∧ j=1)) ∧
     (1-u)*(price u d - bonus u d)= j*(1-u-a) := by
  have tp : 1-u ≠ 0 := by linarith
  have f : (1-u)*bonus u d = min d (min u (1-d)) :=
    mul_div_cancel₀ _ tp
  by_cases l : d ≤ 1/2
  · rw [mul_sub,pform h l,f,min_eq_left (show u ≤ 1-d by linarith)]
    rcases le_total d u with e|e
    · exact ⟨1-u,2,by linarith,le_rfl,by linarith,Or.inl rfl,by
        rw [min_eq_left e,max_eq_right (by linarith)]; ring⟩
    · exact ⟨1-d,2,by linarith,by linarith,by linarith,Or.inl rfl,by
        rw [min_eq_right e,max_eq_left (by linarith)]; ring⟩
  · have le := min_le_left u (1-d)
    refine ⟨min u (1-d),1,le_min hu (by linarith),by linarith,
      by linarith [min_le_right u (1-d)],Or.inr ⟨le,rfl⟩,?_⟩
    rw [mul_sub,psat h (by linarith),f,min_eq_right (show min u (1-d) ≤ d by linarith)]
    ring
namespace Space
variable {ι : Type*} {G : Space ι} {d : ι → ℝ} {v : ι} {l r : List ι}
lemma combine {x y e f K : ℝ} (p : G.Arm d v l x e) (q : G.Arm d v r y f)
    (ok : ∀ a b, tot d a ≤ x → tot d b ≤ y →
      G.Sol d (v::(a++b)) (G.walk v a+G.walk v b+K)) :
    G.Sol d (v::(l++r)) (G.walk v l+G.walk v r+e+f+K) := by
  obtain ⟨a,a',i,u,h,t,w⟩ := p
  obtain ⟨b,b',j,k,m,n,o⟩ := q
  apply ((ok a b h m).pair (t.pair n)).weaken _ (by linarith)
  apply Perm.symm
  apply Perm.cons
  apply (u.append k).trans
  simp only [append_assoc]
  change Perm _ ((a ++ b) ++ (a' ++ b'))
  rw [append_assoc]
  exact (perm_append_comm_assoc a' b b').append_left a

/-- The existential cost and feasibility assertion of Lemma 2. -/
theorem lemma2 (G : Space ι) (hd : demand d) {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 1/2)
    (v : ι) (l r : List ι) :
    G.Sol d (v::(l++r)) (G.walk v l + G.walk v r +
      tot (G.charge d u) (v::(l++r)) - bonus u (d v)*G.h v) := by
  obtain ⟨a,j,ha,ar,ad,hj,id⟩ := choiceOfCut (hd v).1 (hd v).2 hu h
  let t := 1-u
  let c := tot (G.charge d u) (v::(l++r)) - bonus u (d v)*G.h v
  have tp : 0 < t := by unfold t; linarith
  have bal : t*tot (G.charge d u) l + t*tot (G.charge d u) r +
      j*G.h v*(t-a) ≤ c*t := by
    unfold c t
    rw [tcons,tapp]
    unfold charge
    linarith [congrArg (fun w : ℝ => w*G.h v) id]
  rcases reflectCells tp ha ar (G.armTile hd hu h v l) (G.armTile hd hu h v r) bal with good|bad
  · obtain ⟨x,i,k,_,_,p,q,e⟩ := good
    apply (combine (K:=0) p q ?_).mono (by unfold c at e; linarith)
    intro A B m n
    rw [add_zero]
    exact solDouble (by linarith)
  · obtain ⟨x,i,k,lo,hi,p,q,e⟩ := bad
    apply (combine (K:=j*G.h v) p q ?_).mono (by unfold c at e; linarith)
    intro A B m n
    unfold t at *
    rcases hj with hj|⟨au,hj⟩
    · have sp := solSeparate (G:=G) v (p:=A) (q:=B) (d:=d) (by linarith) (by linarith)
      exact ((solOne hd v).pair sp).mono (by rw [hj]; linarith)
    · have sp : G.Sol d (A++B) (G.walk v A+G.walk v B) := solSkip (by linarith)
      exact ((solOne hd v).pair sp).mono (by rw [hj]; linarith)
end Space
end UC
