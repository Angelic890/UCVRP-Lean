import UCVRP.Route
noncomputable section
namespace UC
open Finset
set_option maxHeartbeats 1200000
variable {ι : Type*}
noncomputable def mark (d : ℝ) := g+min d (min b (1-d))
lemma markEq (d : ℝ) : mark d = g*(1+bonus b d) := by
  unfold mark bonus g
  rw [mul_add,mul_one,mul_div_cancel₀ _ (show 1-b ≠ 0 by linarith [bh])]
lemma markLower {d : ℝ} (h : 0 ≤ d) (u : d ≤ 1) : g ≤ mark d := by
  exact le_add_of_nonneg_right (le_min h (le_min bp.le (sub_nonneg.2 u)))
lemma markUpper (d : ℝ) : mark d ≤ 1 := by
  unfold mark g
  linarith [show min d (min b (1-d)) ≤ b from (min_le_right ..).trans (min_le_left ..)]
lemma clip {d : ℝ} (_h : 0 ≤ d) (_u : d ≤ 1) :
    let x := min d (1/2)
    P x = P d ∧ N x = N d ∧ g+min x b ≤ mark d+(d-x) := by
  dsimp only
  rcases le_total d (1/2) with e|e
  · rw [min_eq_left e]
    unfold mark
    rw [min_eq_left (show b ≤ 1-d by linarith [bh])]
    simp
  · rw [min_eq_right e]
    unfold P N mark
    rw [psat bh.le e,psat (ab.le.trans bh.le) e,psat bh.le (le_refl (1/2)),
      psat (ab.le.trans bh.le) (le_refl (1/2)),min_eq_right bh.le,
      min_eq_right (show min b (1-d) ≤ d from (min_le_left ..).trans (bh.le.trans e))]
    refine ⟨rfl,rfl,?_⟩
    rcases le_total b (1-d) with hh|hh
    · rw [min_eq_left hh]; linarith
    rw [min_eq_right hh]; linarith [bh]
/-- Homogeneous form. M is in distance units, multiplied by the weight b.
Taking C = 1 and least valid w,T,M gives exactly Proposition 6. -/
theorem proposition6 (I : Finset ι) (d h : ι → ℝ) (C w T M : ℝ)
    (dem : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ 1)
    (load : ∑ i ∈ I, d i ≤ 1)
    (rad : ∀ i ∈ I, 0 ≤ h i ∧ h i ≤ w)
    (hw : 0 ≤ w) (wc : w ≤ C)
    (gt : g*w ≤ T) (marker : ∀ i ∈ I, mark (d i)*h i ≤ T)
    (hm : 0 ≤ M)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → N (d i)*h i+N (d j)*h j ≤ M+b*C) :
    (∑ i ∈ I, P (d i)*h i) ≤ s*C+b*w+T+M := by
  rcases hw.eq_or_lt with he|wp
  · have e : (∑ i ∈ I, P (d i)*h i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [show h i=0 by linarith [(rad i hi).1,(rad i hi).2],mul_zero]
    rw [e]
    linarith [mul_nonneg sp.le (hw.trans wc),mul_nonneg gp.le hw,mul_nonneg bp.le hw]
  let x i := min (d i) (1/2)
  let D := ∑ i ∈ I, (d i - x i)
  have dx (i) (_ : i ∈ I) : 0 ≤ d i-x i := sub_nonneg.2 (min_le_left ..)
  have dn : 0 ≤ D := sum_nonneg dx
  have ll : (∑ i ∈ I, x i)+D ≤ 1 := by
    unfold D; rw [sum_sub_distrib]; linarith
  have cl (i) (hi : i ∈ I) : P (x i)=P (d i) ∧ N (x i)=N (d i) ∧
      g+min (x i) b ≤ mark (d i)+(d i-x i) := clip (dem i hi).1 (dem i hi).2
  let r i := h i/w
  let z := min b ((T+w*D)/w-g)
  let L := (M+b*(C-w))/w
  have zn : 0 ≤ z := le_min bp.le (sub_nonneg.2 ((le_div_iff₀ wp).2
    (by linarith [mul_nonneg hw dn])))
  have zu : z ≤ b := min_le_left ..
  have zt : z*w ≤ T+w*D-g*w := by
    have e : z+g ≤ (T+w*D)/w := by linarith [show z ≤ (T+w*D)/w-g from min_le_right ..]
    linarith [(le_div_iff₀ wp).1 e]
  have ln : 0 ≤ L := div_nonneg (add_nonneg hm (mul_nonneg bp.le (sub_nonneg.2 wc))) hw
  have adm1 (i) (hi : i ∈ I) : adm (x i) (r i) z := by
    have xp : 0 ≤ x i := le_min (dem i hi).1 (by norm_num)
    have rp : 0 ≤ r i := div_nonneg (rad i hi).1 hw
    have ru : r i ≤ 1 := (div_le_iff₀ wp).2 (by simpa using (rad i hi).2)
    refine ⟨xp,min_le_right ..,rp,ru,?_⟩
    apply sub_le_iff_le_add'.mp
    apply le_min
    · have k : g+min (x i) b ≤ 1 := by unfold g; linarith [min_le_right (x i) b]
      linarith [mul_le_of_le_one_left rp k,show g+b=1 by unfold g; ring]
    · apply sub_le_sub_right
      unfold r
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hw
      have dD : d i-x i ≤ D := single_le_sum (f:=fun j => d j-x j) dx hi
      have qq := mul_le_mul_of_nonneg_right (cl i hi).2.2 (rad i hi).1
      linarith [marker i hi,mul_le_mul dD (rad i hi).2 (rad i hi).1 dn]
  have pp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → N (x i)*r i+N (x j)*r j ≤ L+b := by
    intro i hi j hj ij
    unfold r L
    rw [(cl i hi).2.1,(cl j hj).2.1,← mul_div_assoc,← mul_div_assoc,← add_div]
    apply (div_le_iff₀ wp).2
    rw [add_mul,div_mul_cancel₀ _ wp.ne']
    linarith [pair i hi j hj ij]
  have hsum := excess I x r z L adm1 zn zu ln (by linarith) pp
  have id (i) (hi : i ∈ I) :
      w*E (x i) (r i) = P (d i)*h i - (1+s)*w*x i := by
    unfold E r
    rw [(cl i hi).1]
    field_simp; ring
  have q := mul_le_mul_of_nonneg_left hsum hw
  rw [mul_sum, sum_congr rfl id, sum_sub_distrib,← mul_sum, mul_add] at q
  have lc : w*L=M+b*(C-w) := mul_div_cancel₀ _ wp.ne'
  have m1 := mul_le_mul_of_nonneg_left ll (show 0 ≤ (1+s)*w by have := sp; positivity)
  have m2 := mul_nonneg (sub_nonneg.2 sb.le) (sub_nonneg.2 wc)
  have m3 := mul_nonneg (mul_nonneg sp.le hw) dn
  unfold g at zt
  linarith only [q,lc,zt,m1,m2,m3]
end UC
