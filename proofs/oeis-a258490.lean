import OMAStatements.S_oeis_a258490
import Mathlib

namespace OMA.P258490

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma half (a : PowerSeries ℚ) (h : 2 * a = 0) : a = 0 := by
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at h'
    norm_num at h'
  exact (mul_eq_zero.mp h).resolve_left h2

/-- Differentiating a relation H = a W + b U. -/
lemma mod_d0 (W U H a b a' b' : PowerSeries ℚ) (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (e0 : H = a * W + b * U) :
    derivative ℚ H = a' * W + a * derivative ℚ W + b' * U + b * derivative ℚ U := by
  have h := congrArg (derivative ℚ) e0
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb] at h
  linear_combination h

/-- Differentiating a relation in a two-dimensional module closed under the derivative. -/
lemma mod_d (W U H K K' p q r s a b a' b' : PowerSeries ℚ) (hK : derivative ℚ K = K')
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (hW : K * derivative ℚ W = p * W + q * U) (hU : K * derivative ℚ U = r * W + s * U)
    (e1 : K * derivative ℚ H = a * W + b * U) :
    K * (K' * derivative ℚ H + K * derivative ℚ (derivative ℚ H))
      = (a' * K + a * p + b * r) * W + (b' * K + a * q + b * s) * U := by
  have h := congrArg (derivative ℚ) e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [hK, ha, hb] at h
  linear_combination K * h + a * hW + b * hU

lemma coeff_theta (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * derivative ℚ F) = (k : ℚ) * coeff k F := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma theta2 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ G)
    = X * derivative ℚ G + X ^ 2 * derivative ℚ (derivative ℚ G) := by
  rw [Derivation.leibniz, derivative_X]
  simp only [smul_eq_mul]
  ring

lemma theta3 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))
    = X * derivative ℚ G + 3 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)) := by
  rw [theta2]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero]
  push_cast
  ring

lemma ord3_d (G z0 z0' z1 z1' z2 z2' z3 z3' v v' : PowerSeries ℚ) (h0 : derivative ℚ z0 = z0')
    (h1 : derivative ℚ z1 = z1') (h2 : derivative ℚ z2 = z2') (h3 : derivative ℚ z3 = z3')
    (hv : derivative ℚ v = v')
    (h : z0 * G + z1 * derivative ℚ G + z2 * derivative ℚ (derivative ℚ G)
      + z3 * derivative ℚ (derivative ℚ (derivative ℚ G)) = v) :
    z0' * G + (z0 + z1') * derivative ℚ G + (z1 + z2') * derivative ℚ (derivative ℚ G)
      + (z2 + z3') * derivative ℚ (derivative ℚ (derivative ℚ G))
      + z3 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) = v' := by
  have h' := congrArg (derivative ℚ) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [h0, h1, h2, h3, hv] at h'
  linear_combination h'

lemma dDF : derivative ℚ (1 - 8 * X : PowerSeries ℚ) = -8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDK : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dM : derivative ℚ (2 - 24 * X + 64 * X ^ 2 : PowerSeries ℚ) = -24 + 128 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dal0 : derivative ℚ (-1 + 5 * X - 4 * X ^ 2 : PowerSeries ℚ) = 5 - 8 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dbe0 : derivative ℚ (2 - 20 * X + 18 * X ^ 2 : PowerSeries ℚ) = -20 + 36 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma da1 : derivative ℚ (18 - 208 * X + 704 * X ^ 2 - 640 * X ^ 3 : PowerSeries ℚ) = -208 + 1408 * X - 1920 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma db1 : derivative ℚ (-48 + 696 * X - 2856 * X ^ 2 + 2880 * X ^ 3 : PowerSeries ℚ) = 696 - 5712 * X + 8640 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3 : PowerSeries ℚ) = 56 - 392 * X + 432 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDp : derivative ℚ (56 - 392 * X + 432 * X ^ 2 : PowerSeries ℚ) = -392 + 864 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dP1 : derivative ℚ (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3 : PowerSeries ℚ) = 15 - 76 * X - 72 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dP1p : derivative ℚ (15 - 76 * X - 72 * X ^ 2 : PowerSeries ℚ) = -76 - 144 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx0 : derivative ℚ (-352 + 9072 * X - 91344 * X ^ 2 + 458384 * X ^ 3 - 1216656 * X ^ 4 + 1684416 * X ^ 5 - 1147648 * X ^ 6 + 304128 * X ^ 7 : PowerSeries ℚ) = 9072 - 182688 * X + 1375152 * X ^ 2 - 4866624 * X ^ 3 + 8422080 * X ^ 4 - 6885888 * X ^ 5 + 2128896 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx1 : derivative ℚ (248 - 7784 * X + 100344 * X ^ 2 - 686248 * X ^ 3 + 2684080 * X ^ 4 - 6043152 * X ^ 5 + 7538816 * X ^ 6 - 4802816 * X ^ 7 + 1216512 * X ^ 8 : PowerSeries ℚ) = -7784 + 200688 * X - 2058744 * X ^ 2 + 10736320 * X ^ 3 - 30215760 * X ^ 4 + 45232896 * X ^ 5 - 33619712 * X ^ 6 + 9732096 * X ^ 7 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx2 : derivative ℚ (-12 + 472 * X - 7784 * X ^ 2 + 70080 * X ^ 3 - 376076 * X ^ 4 + 1233928 * X ^ 5 - 2444448 * X ^ 6 + 2790016 * X ^ 7 - 1671680 * X ^ 8 + 405504 * X ^ 9 : PowerSeries ℚ) = 472 - 15568 * X + 210240 * X ^ 2 - 1504304 * X ^ 3 + 6169640 * X ^ 4 - 14666688 * X ^ 5 + 19530112 * X ^ 6 - 13373440 * X ^ 7 + 3649536 * X ^ 8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx3 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx4 : derivative ℚ (-360 * X + 9816 * X ^ 2 - 90904 * X ^ 3 + 361704 * X ^ 4 - 585504 * X ^ 5 + 241024 * X ^ 6 - 50688 * X ^ 7 : PowerSeries ℚ) = -360 + 19632 * X - 272712 * X ^ 2 + 1446816 * X ^ 3 - 2927520 * X ^ 4 + 1446144 * X ^ 5 - 354816 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma nz_cu : (16 - 192 * X + 512 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (16 - 192 * X + 512 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (12 - 256 * X + 2108 * X ^ 2 - 8488 * X ^ 3 + 17248 * X ^ 4 - 16256 * X ^ 5 + 5632 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (12 - 256 * X + 2108 * X ^ 2 - 8488 * X ^ 3 + 17248 * X ^ 4 - 16256 * X ^ 5 + 5632 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_cgu : (-20736 + 331776 * X - 1617408 * X ^ 2 + 3068928 * X ^ 3 - 2509056 * X ^ 4 + 746496 * X ^ 5 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_cg : (X ^ 0 * (-20736 + 331776 * X - 1617408 * X ^ 2 + 3068928 * X ^ 3 - 2509056 * X ^ 4 + 746496 * X ^ 5) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cgu

lemma hF1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : 2 * (1 - 8 * X) * derivative ℚ T = (-8) * T := by
  have hF' : T * T = 1 - 8 * X := by linear_combination hT
  have h := congrArg (derivative ℚ) hF'
  rw [Derivation.leibniz, dDF] at h
  simp only [smul_eq_mul] at h
  linear_combination T * h - 2 * derivative ℚ T * hT

lemma hK1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : 2 * (1 - 4 * X) * derivative ℚ W = (-4) * W := by
  have hK' : W * W = 1 - 4 * X := by linear_combination hW
  have h := congrArg (derivative ℚ) hK'
  rw [Derivation.leibniz, dDK] at h
  simp only [smul_eq_mul] at h
  linear_combination W * h - 2 * derivative ℚ W * hW

lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : (2 - 24 * X + 64 * X ^ 2) * derivative ℚ T = (-8 + 32 * X) * T + (0) * W := by
  linear_combination (1 - 4 * X) * hF1 T W G hT hW hG

lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : (2 - 24 * X + 64 * X ^ 2) * derivative ℚ W = (0) * T + (-4 + 32 * X) * W := by
  linear_combination (1 - 8 * X) * hK1 T W G hT hW hG

/-- The generating function in the module spanned by 1, F and K. -/
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3)) = (-1 + 5 * X - 4 * X ^ 2) * T + (2 - 20 * X + 18 * X ^ 2) * W := by
  have hm : (X ^ 0 * (-20736 + 331776 * X - 1617408 * X ^ 2 + 3068928 * X ^ 3 - 2509056 * X ^ 4 + 746496 * X ^ 5)) * (((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3)) - ((-1 + 5 * X - 4 * X ^ 2) * T + (2 - 20 * X + 18 * X ^ 2) * W)) = 0 := by
    linear_combination (-1728 * W + 5184 * T * W + 27648 * X * W - 82944 * X * T * W - 134784 * X ^ 2 * W + 404352 * X ^ 2 * T * W + 255744 * X ^ 3 * W - 767232 * X ^ 3 * T * W - 209088 * X ^ 4 * W + 627264 * X ^ 4 * T * W + 62208 * X ^ 5 * W - 186624 * X ^ 5 * T * W) * hG + (-46656 * W + 31104 * W ^ 2 - 93312 * W ^ 2 * G + 793152 * X * W - 482112 * X * W ^ 2 + 1586304 * X * W ^ 2 * G - 4385664 * X ^ 2 * W + 2177280 * X ^ 2 * W ^ 2 - 8771328 * X ^ 2 * W ^ 2 * G + 10544256 * X ^ 3 * W - 3390336 * X ^ 3 * W ^ 2 + 21088512 * X ^ 3 * W ^ 2 * G - 12550464 * X ^ 4 * W + 1461888 * X ^ 4 * W ^ 2 - 25100928 * X ^ 4 * W ^ 2 * G + 7324992 * X ^ 5 * W + 762048 * X ^ 5 * W ^ 2 + 14649984 * X ^ 5 * W ^ 2 * G - 1679616 * X ^ 6 * W - 559872 * X ^ 6 * W ^ 2 - 3359232 * X ^ 6 * W ^ 2 * G) * hT + (20736 - 82944 * G + 20736 * T - 559872 * X + 2156544 * X * G - 352512 * X * T + 5142528 * X ^ 2 - 20487168 * X ^ 2 * G + 1949184 * X ^ 2 * T - 18869760 * X ^ 3 + 88915968 * X ^ 3 * G - 4686336 * X ^ 3 * T + 26562816 * X ^ 4 - 191020032 * X ^ 4 * G + 5577984 * X ^ 4 * T - 9932544 * X ^ 5 + 213829632 * X ^ 5 * G - 3255552 * X ^ 5 * T - 6842880 * X ^ 6 - 120185856 * X ^ 6 * G + 746496 * X ^ 6 * T + 4478976 * X ^ 7 + 26873856 * X ^ 7 * G) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_cg
  linear_combination this

lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : (2 - 24 * X + 64 * X ^ 2) * derivative ℚ ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3)) = (18 - 208 * X + 704 * X ^ 2 - 640 * X ^ 3) * T + (-48 + 696 * X - 2856 * X ^ 2 + 2880 * X ^ 3) * W := by
  have h := mod_d0 T W ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3)) (-1 + 5 * X - 4 * X ^ 2) (2 - 20 * X + 18 * X ^ 2) (5 - 8 * X) (-20 + 36 * X) dal0 dbe0 (e0 T W G hT hW hG)
  linear_combination (2 - 24 * X + 64 * X ^ 2) * h + (-1 + 5 * X - 4 * X ^ 2) * hW1 T W G hT hW hG + (2 - 20 * X + 18 * X ^ 2) * hU1 T W G hT hW hG

lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : (2 - 24 * X + 64 * X ^ 2) * ((-24 + 128 * X) * derivative ℚ ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3)) + (2 - 24 * X + 64 * X ^ 2) * derivative ℚ (derivative ℚ ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3))))
    = (-560 + 10048 * X - 63232 * X ^ 2 + 163840 * X ^ 3 - 143360 * X ^ 4) * T + (1584 - 32448 * X + 232608 * X ^ 2 - 675840 * X ^ 3 + 645120 * X ^ 4) * W := by
  have h := mod_d T W ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3)) (2 - 24 * X + 64 * X ^ 2) (-24 + 128 * X) (-8 + 32 * X) (0) (0) (-4 + 32 * X)
    (18 - 208 * X + 704 * X ^ 2 - 640 * X ^ 3) (-48 + 696 * X - 2856 * X ^ 2 + 2880 * X ^ 3) (-208 + 1408 * X - 1920 * X ^ 2) (696 - 5712 * X + 8640 * X ^ 2) dM da1 db1 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : (3 - 76 * X + 735 * X ^ 2 - 3398 * X ^ 3 + 7696 * X ^ 4 - 7776 * X ^ 5 + 2816 * X ^ 6) * derivative ℚ (derivative ℚ ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3))) + (22 - 462 * X + 3492 * X ^ 2 - 11740 * X ^ 3 + 17136 * X ^ 4 - 8448 * X ^ 5) * derivative ℚ ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3))
    + (102 - 1368 * X + 6780 * X ^ 2 - 13680 * X ^ 3 + 10560 * X ^ 4) * ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3)) = 0 := by
  have hm : (X ^ 0 * (16 - 192 * X + 512 * X ^ 2)) * ((3 - 76 * X + 735 * X ^ 2 - 3398 * X ^ 3 + 7696 * X ^ 4 - 7776 * X ^ 5 + 2816 * X ^ 6) * derivative ℚ (derivative ℚ ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3))) + (22 - 462 * X + 3492 * X ^ 2 - 11740 * X ^ 3 + 17136 * X ^ 4 - 8448 * X ^ 5) * derivative ℚ ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3))
      + (102 - 1368 * X + 6780 * X ^ 2 - 13680 * X ^ 3 + 10560 * X ^ 4) * ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3))) = 0 := by
    linear_combination (1632 - 41472 * X + 423360 * X ^ 2 - 2221056 * X ^ 3 + 6266880 * X ^ 4 - 9031680 * X ^ 5 + 5406720 * X ^ 6) * e0 T W G hT hW hG + (464 - 9072 * X + 63680 * X ^ 2 - 195488 * X ^ 3 + 253056 * X ^ 4 - 112640 * X ^ 5) * e1 T W G hT hW hG + (12 - 160 * X + 636 * X ^ 2 - 840 * X ^ 3 + 352 * X ^ 4) * e2 T W G hT hW hG
  exact (mul_eq_zero.mp hm).resolve_left nz_c

lemma dH_eq (G : PowerSeries ℚ) : derivative ℚ ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3))
    = (56 - 392 * X + 432 * X ^ 2) * G + (-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * derivative ℚ G - (15 - 76 * X - 72 * X ^ 2) := by
  rw [map_sub, Derivation.leibniz, dD, dP1]
  simp only [smul_eq_mul]
  ring

lemma ddH_eq (G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * G - (-1 + 15 * X - 38 * X ^ 2 - 24 * X ^ 3)))
    = (-392 + 864 * X) * G + (112 - 784 * X + 864 * X ^ 2) * derivative ℚ G + (-4 + 56 * X - 196 * X ^ 2 + 144 * X ^ 3) * derivative ℚ (derivative ℚ G) - (-76 - 144 * X) := by
  rw [dH_eq, map_sub, map_add, Derivation.leibniz, Derivation.leibniz, dDp, dD, dP1p]
  simp only [smul_eq_mul]
  ring

/-- The derived differential equation of G. -/
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : (-352 + 9072 * X - 91344 * X ^ 2 + 458384 * X ^ 3 - 1216656 * X ^ 4 + 1684416 * X ^ 5 - 1147648 * X ^ 6 + 304128 * X ^ 7) * G + (248 - 7784 * X + 100344 * X ^ 2 - 686248 * X ^ 3 + 2684080 * X ^ 4 - 6043152 * X ^ 5 + 7538816 * X ^ 6 - 4802816 * X ^ 7 + 1216512 * X ^ 8) * derivative ℚ G + (-12 + 472 * X - 7784 * X ^ 2 + 70080 * X ^ 3 - 376076 * X ^ 4 + 1233928 * X ^ 5 - 2444448 * X ^ 6 + 2790016 * X ^ 7 - 1671680 * X ^ 8 + 405504 * X ^ 9) * derivative ℚ (derivative ℚ G) = -360 * X + 9816 * X ^ 2 - 90904 * X ^ 3 + 361704 * X ^ 4 - 585504 * X ^ 5 + 241024 * X ^ 6 - 50688 * X ^ 7 := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : (-7925280 * X ^ 2 + 25018848 * X ^ 3 + 64838796 * X ^ 4 - 393491304 * X ^ 5) * G + (5583720 * X ^ 2 - 21747048 * X ^ 3 - 285665106 * X ^ 4 + 1650889536 * X ^ 5 - 2378261736 * X ^ 6) * derivative ℚ G + (-270180 * X ^ 2 - 1894596 * X ^ 3 + 96119928 * X ^ 4 - 723693978 * X ^ 5 + 1945858146 * X ^ 6 - 1597050432 * X ^ 7) * derivative ℚ (derivative ℚ G) + (187316 * X ^ 3 - 4865671 * X ^ 4 + 46541694 * X ^ 5 - 200071007 * X ^ 6 + 372686740 * X ^ 7 - 214479072 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-2485920 * X ^ 3 - 48860466 * X ^ 4 + 65581884 * X ^ 5) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hp : (-352 + 9072 * X - 91344 * X ^ 2 + 458384 * X ^ 3 - 1216656 * X ^ 4 + 1684416 * X ^ 5 - 1147648 * X ^ 6 + 304128 * X ^ 7) * G + (248 - 7784 * X + 100344 * X ^ 2 - 686248 * X ^ 3 + 2684080 * X ^ 4 - 6043152 * X ^ 5 + 7538816 * X ^ 6 - 4802816 * X ^ 7 + 1216512 * X ^ 8) * derivative ℚ G + (-12 + 472 * X - 7784 * X ^ 2 + 70080 * X ^ 3 - 376076 * X ^ 4 + 1233928 * X ^ 5 - 2444448 * X ^ 6 + 2790016 * X ^ 7 - 1671680 * X ^ 8 + 405504 * X ^ 9) * derivative ℚ (derivative ℚ G) + (0) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -360 * X + 9816 * X ^ 2 - 90904 * X ^ 3 + 361704 * X ^ 4 - 585504 * X ^ 5 + 241024 * X ^ 6 - 50688 * X ^ 7 := by linear_combination h0
  have h1 := ord3_d G (-352 + 9072 * X - 91344 * X ^ 2 + 458384 * X ^ 3 - 1216656 * X ^ 4 + 1684416 * X ^ 5 - 1147648 * X ^ 6 + 304128 * X ^ 7) (9072 - 182688 * X + 1375152 * X ^ 2 - 4866624 * X ^ 3 + 8422080 * X ^ 4 - 6885888 * X ^ 5 + 2128896 * X ^ 6) (248 - 7784 * X + 100344 * X ^ 2 - 686248 * X ^ 3 + 2684080 * X ^ 4 - 6043152 * X ^ 5 + 7538816 * X ^ 6 - 4802816 * X ^ 7 + 1216512 * X ^ 8) (-7784 + 200688 * X - 2058744 * X ^ 2 + 10736320 * X ^ 3 - 30215760 * X ^ 4 + 45232896 * X ^ 5 - 33619712 * X ^ 6 + 9732096 * X ^ 7) (-12 + 472 * X - 7784 * X ^ 2 + 70080 * X ^ 3 - 376076 * X ^ 4 + 1233928 * X ^ 5 - 2444448 * X ^ 6 + 2790016 * X ^ 7 - 1671680 * X ^ 8 + 405504 * X ^ 9) (472 - 15568 * X + 210240 * X ^ 2 - 1504304 * X ^ 3 + 6169640 * X ^ 4 - 14666688 * X ^ 5 + 19530112 * X ^ 6 - 13373440 * X ^ 7 + 3649536 * X ^ 8) (0) (0) (-360 * X + 9816 * X ^ 2 - 90904 * X ^ 3 + 361704 * X ^ 4 - 585504 * X ^ 5 + 241024 * X ^ 6 - 50688 * X ^ 7) (-360 + 19632 * X - 272712 * X ^ 2 + 1446816 * X ^ 3 - 2927520 * X ^ 4 + 1446144 * X ^ 5 - 354816 * X ^ 6) dx0 dx1 dx2 dx3 dx4 hp
  have hm : (X ^ 0 * (12 - 256 * X + 2108 * X ^ 2 - 8488 * X ^ 3 + 17248 * X ^ 4 - 16256 * X ^ 5 + 5632 * X ^ 6)) * ((-7925280 * X ^ 2 + 25018848 * X ^ 3 + 64838796 * X ^ 4 - 393491304 * X ^ 5) * G + (5583720 * X ^ 2 - 21747048 * X ^ 3 - 285665106 * X ^ 4 + 1650889536 * X ^ 5 - 2378261736 * X ^ 6) * derivative ℚ G + (-270180 * X ^ 2 - 1894596 * X ^ 3 + 96119928 * X ^ 4 - 723693978 * X ^ 5 + 1945858146 * X ^ 6 - 1597050432 * X ^ 7) * derivative ℚ (derivative ℚ G) + (187316 * X ^ 3 - 4865671 * X ^ 4 + 46541694 * X ^ 5 - 200071007 * X ^ 6 + 372686740 * X ^ 7 - 214479072 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-2485920 * X ^ 3 - 48860466 * X ^ 4 + 65581884 * X ^ 5)) = 0 := by
    linear_combination (270180 * X ^ 2 - 4481124 * X ^ 3 + 13565256 * X ^ 4) * h0 + (-187316 * X ^ 3 + 1493983 * X ^ 4 - 2978876 * X ^ 5) * h1
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) : C (-7925280 : ℚ) * (X ^ 2 * (G)) + C (25018848 : ℚ) * (X ^ 3 * (G)) + C (64838796 : ℚ) * (X ^ 4 * (G)) + C (-393491304 : ℚ) * (X ^ 5 * (G)) + C (644812 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-2253026 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-24783588 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (37886858 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (450404870 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-1210169448 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (-832128 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (12702417 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-43505154 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-123480957 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (827797926 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-953613216 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (187316 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-4865671 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (46541694 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-200071007 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (372686740 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-214479072 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (-2485920 : ℚ) * X ^ 3 + C (-48860466 : ℚ) * X ^ 4 + C (65581884 : ℚ) * X ^ 5) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-832128 + 12702417 * X - 43505154 * X ^ 2 - 123480957 * X ^ 3 + 827797926 * X ^ 4 - 953613216 * X ^ 5) * theta2 G + (187316 - 4865671 * X + 46541694 * X ^ 2 - 200071007 * X ^ 3 + 372686740 * X ^ 4 - 214479072 * X ^ 5) * theta3 G

lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 8 * X) (hW : W ^ 2 = 1 - 4 * X) (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X)) (N : ℕ) : ((644812) * ((N : ℚ) + 8) ^ 1 + (-832128) * ((N : ℚ) + 8) ^ 2 + (187316) * ((N : ℚ) + 8) ^ 3) * coeff (N + 8) G + ((19821114) * ((N : ℚ) + 8) ^ 0 + (-42254873) * ((N : ℚ) + 8) ^ 1 + (27299430) * ((N : ℚ) + 8) ^ 2 + (-4865671) * ((N : ℚ) + 8) ^ 3) * coeff (N + 7) G + ((-504712272) * ((N : ℚ) + 8) ^ 0 + (707737356) * ((N : ℚ) + 8) ^ 1 + (-322755318) * ((N : ℚ) + 8) ^ 2 + (46541694) * ((N : ℚ) + 8) ^ 3) * coeff (N + 6) G + ((4201946850) * ((N : ℚ) + 8) ^ 0 + (-4623144589) * ((N : ℚ) + 8) ^ 1 + (1677158106) * ((N : ℚ) + 8) ^ 2 + (-200071007) * ((N : ℚ) + 8) ^ 3) * coeff (N + 5) G + ((-12343965228) * ((N : ℚ) + 8) ^ 0 + (11716984982) * ((N : ℚ) + 8) ^ 1 + (-3644442954) * ((N : ℚ) + 8) ^ 2 + (372686740) * ((N : ℚ) + 8) ^ 3) * coeff (N + 4) G + ((8626909536) * ((N : ℚ) + 8) ^ 0 + (-7759967688) * ((N : ℚ) + 8) ^ 1 + (2263572864) * ((N : ℚ) + 8) ^ 2 + (-214479072) * ((N : ℚ) + 8) ^ 3) * coeff (N + 3) G = 0 := by
  have h := congrArg (coeff (N + 8)) (hTC T W G hT hW hG)
  have e2_0 : coeff (N + 8) (X ^ 2 * (G)) = ((N : ℚ) + 6) ^ 0 * coeff (N + 6) G := by
    rw [show N + 8 = N + 6 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 8) (X ^ 3 * (G)) = ((N : ℚ) + 5) ^ 0 * coeff (N + 5) G := by
    rw [show N + 8 = N + 5 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 8) (X ^ 4 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e5_0 : coeff (N + 8) (X ^ 5 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 8 = N + 3 + 5 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 8) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 8) ^ 1 * coeff (N + 8) G := by
    rw [show N + 8 = N + 8 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 8) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 7) ^ 1 * coeff (N + 7) G := by
    rw [show N + 8 = N + 7 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 8) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 6) ^ 1 * coeff (N + 6) G := by
    rw [show N + 8 = N + 6 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 8) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 8 = N + 5 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 8) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e5_1 : coeff (N + 8) (X ^ 5 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 8 = N + 3 + 5 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 8) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 8) ^ 2 * coeff (N + 8) G := by
    rw [show N + 8 = N + 8 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 8) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 7) ^ 2 * coeff (N + 7) G := by
    rw [show N + 8 = N + 7 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 8) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 6) ^ 2 * coeff (N + 6) G := by
    rw [show N + 8 = N + 6 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 8) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 5) ^ 2 * coeff (N + 5) G := by
    rw [show N + 8 = N + 5 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 8) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_2 : coeff (N + 8) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 8 = N + 3 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 8) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 8) ^ 3 * coeff (N + 8) G := by
    rw [show N + 8 = N + 8 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 8) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 7) ^ 3 * coeff (N + 7) G := by
    rw [show N + 8 = N + 7 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 8) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 6) ^ 3 * coeff (N + 6) G := by
    rw [show N + 8 = N + 6 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_3 : coeff (N + 8) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 5) ^ 3 * coeff (N + 5) G := by
    rw [show N + 8 = N + 5 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_3 : coeff (N + 8) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 4) ^ 3 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_3 : coeff (N + 8) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 8 = N + 3 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s3 : coeff (N + 8) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 8) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 8) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e2_0, e3_0, e4_0, e5_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e0_3, e1_3, e2_3, e3_3, e4_3, e5_3, s3, s4, s5, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P258490

theorem OMA.solution : type_of% @OMA.S_oeis_a258490.main := by
  intro T W G hT _ hW _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 8 := ⟨n - 8, by omega⟩
  have h := OMA.P258490.hrec T W G hT hW hG N
  have t1 : N + 8 - 1 = N + 7 := by omega
  have t2 : N + 8 - 2 = N + 6 := by omega
  have t3 : N + 8 - 3 = N + 5 := by omega
  have t4 : N + 8 - 4 = N + 4 := by omega
  have t5 : N + 8 - 5 = N + 3 := by omega
  simp only [t1, t2, t3, t4, t5]
  push_cast
  linear_combination h
