import UCVRP.Local
noncomputable section
namespace UC
open Finset
set_option maxHeartbeats 1000000
variable {ι : Type*} {x r : ι → ℝ} {z M : ℝ}
lemma heavyLoss {X R : ℝ} (h : adm X R z) (l : b < X) (hz : 0 ≤ z) :
    E X R ≤ z-s*(1/2-X) := by
  have hs : s ≤ (1+s)*(s+2*z) := by nlinarith [sp]
  linarith [(big h l hz).2,mul_le_mul_of_nonneg_right hs (show 0 ≤ 1/2-X by linarith [h.2.1])]
lemma msum (J : Finset ι) (h : ∀ i ∈ J, adm (x i) (r i) z)
    (meds : ∀ i ∈ J, a < x i ∧ x i ≤ b) :
    ∑ i ∈ J, E (x i) (r i) ≤ s*((∑ i ∈ J, x i)-J.card*a) := by
  have f := sum_le_sum (s := J) (fun i hi => med0 (h i hi) (meds i hi).1 (meds i hi).2)
  simpa only [← mul_sum, sum_sub_distrib, sum_const,nsmul_eq_mul] using f

lemma one (J : Finset ι) {X R : ℝ} (h : ∀ i ∈ J, adm (x i) (r i) z)
    (meds : ∀ i ∈ J, a < x i ∧ x i ≤ b)
    (hx : adm X R z) (l : b < X) (hz : 0 ≤ z) (hm : 0 ≤ M)
    (load : X+(∑ i ∈ J, x i) ≤ 1)
    (pair : ∀ i ∈ J, N X*R+N (x i)*r i ≤ M+b) :
    E X R+(∑ i ∈ J, E (x i) (r i)) ≤ z+M := by
  have hb := (big hx l hz).1
  have hl := heavyLoss hx l hz
  have hk : 0 ≤ 1/2-X := by linarith [hx.2.1]
  have fg : g=1-b := rfl
  have bg : b*g=b-b*b := by rw [fg]; ring
  let K := z + M - E X R
  have hk0 : 0 ≤ K := by unfold K; linarith [mul_nonneg sp.le hk]
  have loc (i) (hi : i ∈ J) := medPair (h i hi) (meds i hi).1 (meds i hi).2
  by_cases le2 : J.card ≤ 2
  · have mid (i) (hi : i ∈ J) : E (x i) (r i) ≤ K/2 := by
      unfold K
      linarith [pair i hi,(loc i hi).1, mul_nonneg hz hk]
    have h2 : (J.card:ℝ) ≤ 2 := by exact_mod_cast le2
    have ksum := sum_le_sum mid
    rw [sum_const,nsmul_eq_mul] at ksum
    have fin := mul_le_mul_of_nonneg_right h2 (show 0 ≤ K/2 from div_nonneg hk0 (by norm_num))
    unfold K at *
    linarith
  by_cases eq3 : J.card = 3
  · have aux : ∀ i ∈ J, 3*E (x i) (r i) ≤ K + (s-b)*(x i-1/6) - 2*z*(1/2-X) := by
      intro i hi
      unfold K
      linarith [pair i hi,(loc i hi).2.1]
    by_cases fz : 1/10 ≤ z
    · have ue := sum_le_sum aux
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,eq3,
        Nat.cast_ofNat] at ue
      have h1 := mul_le_mul_of_nonneg_left load (sub_nonneg.mpr sb.le)
      have h2 := mul_nonneg (show 0 ≤ 6*z-(s-b) by linarith [bb.1,ss.2]) hk
      unfold K at ue
      linarith
    · have mid (i) (hi : i ∈ J) : E (x i) (r i) ≤ K/3 := by
        have hh := (meds i hi)
        have zz : (s-b)*(x i-1/6) ≤ (x i-z)/4 := by
          have t := mul_le_mul_of_nonneg_left (show x i-1/6 ≤ 0.15 by linarith [bb.2])
            (sub_nonneg.mpr sb.le)
          linarith [aa.1,ss.2,bb.1]
        unfold K
        linarith [pair i hi,(loc i hi).2.2, mul_nonneg hz hk]
      have ksum := sum_le_sum mid
      rw [sum_const,nsmul_eq_mul,eq3,Nat.cast_ofNat] at ksum
      unfold K at ksum
      linarith
  have ge4 : (4:ℝ) ≤ J.card := by exact_mod_cast (show 4 ≤ J.card by omega)
  have e := msum J h meds
  have q : (1/2:ℝ) ≤ J.card*a := by linarith [mul_le_mul_of_nonneg_right ge4 ap.le,aa.1]
  linarith [mul_le_mul_of_nonneg_left (show (∑ i ∈ J, x i)-J.card*a ≤ 1/2-X by linarith) sp.le]

lemma twoLarge (J : Finset ι) {X R Y S : ℝ}
    (h : ∀ i ∈ J, adm (x i) (r i) z) (meds : ∀ i ∈ J, a < x i ∧ x i ≤ b)
    (hx : adm X R z) (lx : b < X) (hy : adm Y S z) (ly : b < Y)
    (hz : 0 ≤ z) (zu : z ≤ b) (load : X+Y+(∑ i ∈ J, x i) ≤ 1)
    (pair : N X*R+N Y*S ≤ M+b) :
    E X R+E Y S+(∑ i ∈ J, E (x i) (r i)) ≤ z+M := by
  let U := ∑ i ∈ J, E (x i) (r i)
  have e := msum J h meds
  have nn : 0 ≤ ∑ i ∈ J, x i := sum_nonneg (fun i hi => (h i hi).1)
  have u1 : U ≤ s*b := by
    by_cases hj : J = ∅
    · simp [U,hj,mul_nonneg sp.le bp.le]
    have card : (1:ℝ) ≤ J.card := by exact_mod_cast (show 1 ≤ J.card from card_pos.mpr (nonempty_iff_ne_empty.mpr hj))
    exact e.trans (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right card ap.le,aa.1,bb.1]) sp.le)
  have u2 : U ≤ 2*b*(1-X-Y) := by
    apply e.trans
    exact mul_le_mul (by linarith [bb.1,ss.2])
      (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) J.card) ap.le])
      (by
        have j := sum_le_sum (s:=J) (fun i hi => (meds i hi).1.le)
        rw [sum_const,nsmul_eq_mul] at j
        linarith) (by linarith [bp])
  have comb : U ≤ s*(b-z)+2*z*(1-X-Y) := by
    apply le_of_mul_le_mul_left _ bp
    linarith [mul_le_mul_of_nonneg_left u1 (sub_nonneg.2 zu),mul_le_mul_of_nonneg_left u2 hz]
  unfold U at comb
  have q := (big hx lx hz).1
  have w := (big hy ly hz).1
  unfold g at q w
  unfold s at comb
  linarith

lemma threeLarge {X R Y S W V : ℝ}
    (hx : adm X R z) (lx : b < X) (hy : adm Y S z) (ly : b < Y)
    (hw : adm W V z) (lw : b < W) (hz : 0 ≤ z) (zu : z ≤ b)
    (load : X+Y+W ≤ 1) :
    E X R+E Y S+E W V ≤ z := by
  have h := mul_le_mul_of_nonneg_left load (show 0 ≤ (1+s)*(s+2*z) by
    have := sp; positivity)
  have e : 2*z ≤ (1+s)*(s+2*z)/2 := by
    have j := mul_le_mul_of_nonneg_right (show 0.368 ≤ s by linarith [ss.1]) hz
    nlinarith [ss.1,bb.2]
  linarith [(big hx lx hz).2,(big hy ly hz).2,(big hw lw hz).2]
end UC
