import OMAStatements.S_oeis_a135925
import Mathlib

namespace OMA.P135925

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

/-- The first-order differential equation satisfied by a series of the form (P + Q sqrt(Δ)) / D. -/
lemma ode (S Δ D P Q G : PowerSeries ℚ) (hS : S ^ 2 = Δ) (hG : D * G = P + Q * S) :
    2 * Δ * Q * D * derivative ℚ G
      + (2 * Δ * Q * derivative ℚ D - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * D) * G
    = 2 * Δ * Q * derivative ℚ P - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * P := by
  have hS' := congrArg (derivative ℚ) hS
  have hG' := congrArg (derivative ℚ) hG
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at hS' hG'
  push_cast at hS' hG'
  linear_combination (2 * Δ * Q) * hG' - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * hG
    + (Q ^ 2 * S) * hS' - (2 * Q ^ 2 * derivative ℚ S) * hS

/-- Differentiating a first-order equation. -/
lemma ode_d1 (a a' b b' c c' G : PowerSeries ℚ) (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (hc : derivative ℚ c = c') (h : b * G + a * derivative ℚ G = c) :
    b' * G + (a' + b) * derivative ℚ G + a * derivative ℚ (derivative ℚ G) = c' := by
  have h' := congrArg (derivative ℚ) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [ha, hb, hc] at h'
  linear_combination h'

/-- Differentiating a first-order equation twice. -/
lemma ode_d2 (a a' a'' b b' b'' c c' c'' G : PowerSeries ℚ) (ha : derivative ℚ a = a') (ha' : derivative ℚ a' = a'')
    (hb : derivative ℚ b = b') (hb' : derivative ℚ b' = b'')
    (hc : derivative ℚ c = c') (hc' : derivative ℚ c' = c'') (h : b * G + a * derivative ℚ G = c) :
    b'' * G + (a'' + 2 * b') * derivative ℚ G + (2 * a' + b) * derivative ℚ (derivative ℚ G)
      + a * derivative ℚ (derivative ℚ (derivative ℚ G)) = c'' := by
  have h1 := ode_d1 a a' b b' c c' G ha hb hc h
  have h' := congrArg (derivative ℚ) h1
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [ha, ha', hb, hb', hc'] at h'
  linear_combination h'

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

lemma dl1 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (16 * X - 216 * X ^ 2 + 1056 * X ^ 3 - 2152 * X ^ 4 + 1240 * X ^ 5 + 1024 * X ^ 6 - 824 * X ^ 7 - 160 * X ^ 8 + 16 * X ^ 9 : PowerSeries ℚ) = 16 - 432 * X + 3168 * X ^ 2 - 8608 * X ^ 3 + 6200 * X ^ 4 + 6144 * X ^ 5 - 5768 * X ^ 6 - 1280 * X ^ 7 + 144 * X ^ 8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-16 * X + 184 * X ^ 2 - 720 * X ^ 3 + 1016 * X ^ 4 - 72 * X ^ 5 - 640 * X ^ 6 + 72 * X ^ 7 + 48 * X ^ 8 : PowerSeries ℚ) = -16 + 368 * X - 2160 * X ^ 2 + 4064 * X ^ 3 - 360 * X ^ 4 - 3840 * X ^ 5 + 504 * X ^ 6 + 384 * X ^ 7 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-32 * X + 496 * X ^ 2 - 2912 * X ^ 3 + 7792 * X ^ 4 - 8272 * X ^ 5 - 704 * X ^ 6 + 5264 * X ^ 7 - 480 * X ^ 8 - 384 * X ^ 9 : PowerSeries ℚ) = -32 + 992 * X - 8736 * X ^ 2 + 31168 * X ^ 3 - 41360 * X ^ 4 - 4224 * X ^ 5 + 36848 * X ^ 6 - 3840 * X ^ 7 - 3456 * X ^ 8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (32 - 928 * X + 8000 * X ^ 2 - 28288 * X ^ 3 + 37296 * X ^ 4 + 4512 * X ^ 5 - 34288 * X ^ 6 + 3552 * X ^ 7 + 3264 * X ^ 8 : PowerSeries ℚ) = -928 + 16000 * X - 84864 * X ^ 2 + 149184 * X ^ 3 + 22560 * X ^ 4 - 205728 * X ^ 5 + 24864 * X ^ 6 + 26112 * X ^ 7 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (2560 * X ^ 6 - 32768 * X ^ 7 + 133632 * X ^ 8 - 113664 * X ^ 9 - 366592 * X ^ 10 + 374784 * X ^ 11 + 573952 * X ^ 12 - 169984 * X ^ 13 - 456192 * X ^ 14 - 219136 * X ^ 15 - 43008 * X ^ 16 - 3072 * X ^ 17 : PowerSeries ℚ) = 15360 * X ^ 5 - 229376 * X ^ 6 + 1069056 * X ^ 7 - 1022976 * X ^ 8 - 3665920 * X ^ 9 + 4122624 * X ^ 10 + 6887424 * X ^ 11 - 2209792 * X ^ 12 - 6386688 * X ^ 13 - 3287040 * X ^ 14 - 688128 * X ^ 15 - 52224 * X ^ 16 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G = (X ^ 2 + X - 1) * (1 + 2 * X + S) * (1 - 5 * X + 2 * X ^ 2 + (3 * X - 1) * S) ^ 2 * (-1 + 3 * X + 2 * X ^ 2 + (1 - X) * S)) : S ^ 2 = 1 - 4 * X := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G = (X ^ 2 + X - 1) * (1 + 2 * X + S) * (1 - 5 * X + 2 * X ^ 2 + (3 * X - 1) * S) ^ 2 * (-1 + 3 * X + 2 * X ^ 2 + (1 - X) * S)) : (1) * G = (16 * X - 216 * X ^ 2 + 1056 * X ^ 3 - 2152 * X ^ 4 + 1240 * X ^ 5 + 1024 * X ^ 6 - 824 * X ^ 7 - 160 * X ^ 8 + 16 * X ^ 9) + (-16 * X + 184 * X ^ 2 - 720 * X ^ 3 + 1016 * X ^ 4 - 72 * X ^ 5 - 640 * X ^ 6 + 72 * X ^ 7 + 48 * X ^ 8) * S := by
  linear_combination (1) * hG + (-1 + 2 * S - S ^ 2 + 24 * X - 24 * X * S + 8 * X * S ^ 2 - 161 * X ^ 2 + 94 * X ^ 2 * S - 21 * X ^ 2 * S ^ 2 + 405 * X ^ 3 - 134 * X ^ 3 * S + 17 * X ^ 3 * S ^ 2 - 306 * X ^ 4 + 20 * X ^ 4 * S + 6 * X ^ 4 * S ^ 2 - 165 * X ^ 5 + 70 * X ^ 5 * S - 9 * X ^ 5 * S ^ 2 + 188 * X ^ 6 - 12 * X ^ 6 * S + 32 * X ^ 7) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G = (X ^ 2 + X - 1) * (1 + 2 * X + S) * (1 - 5 * X + 2 * X ^ 2 + (3 * X - 1) * S) ^ 2 * (-1 + 3 * X + 2 * X ^ 2 + (1 - X) * S)) : (32 - 928 * X + 8000 * X ^ 2 - 28288 * X ^ 3 + 37296 * X ^ 4 + 4512 * X ^ 5 - 34288 * X ^ 6 + 3552 * X ^ 7 + 3264 * X ^ 8) * G + (-32 * X + 496 * X ^ 2 - 2912 * X ^ 3 + 7792 * X ^ 4 - 8272 * X ^ 5 - 704 * X ^ 6 + 5264 * X ^ 7 - 480 * X ^ 8 - 384 * X ^ 9) * derivative ℚ G = 2560 * X ^ 6 - 32768 * X ^ 7 + 133632 * X ^ 8 - 113664 * X ^ 9 - 366592 * X ^ 10 + 374784 * X ^ 11 + 573952 * X ^ 12 - 169984 * X ^ 13 - 456192 * X ^ 14 - 219136 * X ^ 15 - 43008 * X ^ 16 - 3072 * X ^ 17 := by
  have h := ode S (1 - 4 * X) (1) (16 * X - 216 * X ^ 2 + 1056 * X ^ 3 - 2152 * X ^ 4 + 1240 * X ^ 5 + 1024 * X ^ 6 - 824 * X ^ 7 - 160 * X ^ 8 + 16 * X ^ 9) (-16 * X + 184 * X ^ 2 - 720 * X ^ 3 + 1016 * X ^ 4 - 72 * X ^ 5 - 640 * X ^ 6 + 72 * X ^ 7 + 48 * X ^ 8) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (-32 + 368 * X - 1440 * X ^ 2 + 2032 * X ^ 3 - 144 * X ^ 4 - 1280 * X ^ 5 + 144 * X ^ 6 + 96 * X ^ 7 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G = (X ^ 2 + X - 1) * (1 + 2 * X + S) * (1 - 5 * X + 2 * X ^ 2 + (3 * X - 1) * S) ^ 2 * (-1 + 3 * X + 2 * X ^ 2 + (1 - X) * S)) : (402839205741004 - 8480945375678382 * X + 34105003812730494 * X ^ 2 - 22430197569055514 * X ^ 3 - 32075544070681224 * X ^ 4) * G + (-402839205741004 * X + 3871921961915520 * X ^ 2 - 10908349380844896 * X ^ 3 + 5543128323534662 * X ^ 4 + 7817032085282484 * X ^ 5) * derivative ℚ G + (30715031990396 * X ^ 2 - 291262905844111 * X ^ 3 + 805570866653979 * X ^ 4 - 393057731655406 * X ^ 5 - 539125155360312 * X ^ 6) * derivative ℚ (derivative ℚ G) - (17483921103890240 * X ^ 6 - 96203187527862528 * X ^ 7 + 26860851665524032 * X ^ 8 + 267411638401515712 * X ^ 9 + 107522236010828544 * X ^ 10 - 82029355854002112 * X ^ 11 - 56627815207112768 * X ^ 12 - 8628263825301312 * X ^ 13) = 0 := by
  have h0 := hODE S G hS hG
  have h1 := ode_d1 (-32 * X + 496 * X ^ 2 - 2912 * X ^ 3 + 7792 * X ^ 4 - 8272 * X ^ 5 - 704 * X ^ 6 + 5264 * X ^ 7 - 480 * X ^ 8 - 384 * X ^ 9) (-32 + 992 * X - 8736 * X ^ 2 + 31168 * X ^ 3 - 41360 * X ^ 4 - 4224 * X ^ 5 + 36848 * X ^ 6 - 3840 * X ^ 7 - 3456 * X ^ 8) (32 - 928 * X + 8000 * X ^ 2 - 28288 * X ^ 3 + 37296 * X ^ 4 + 4512 * X ^ 5 - 34288 * X ^ 6 + 3552 * X ^ 7 + 3264 * X ^ 8) (-928 + 16000 * X - 84864 * X ^ 2 + 149184 * X ^ 3 + 22560 * X ^ 4 - 205728 * X ^ 5 + 24864 * X ^ 6 + 26112 * X ^ 7) (2560 * X ^ 6 - 32768 * X ^ 7 + 133632 * X ^ 8 - 113664 * X ^ 9 - 366592 * X ^ 10 + 374784 * X ^ 11 + 573952 * X ^ 12 - 169984 * X ^ 13 - 456192 * X ^ 14 - 219136 * X ^ 15 - 43008 * X ^ 16 - 3072 * X ^ 17) (15360 * X ^ 5 - 229376 * X ^ 6 + 1069056 * X ^ 7 - 1022976 * X ^ 8 - 3665920 * X ^ 9 + 4122624 * X ^ 10 + 6887424 * X ^ 11 - 2209792 * X ^ 12 - 6386688 * X ^ 13 - 3287040 * X ^ 14 - 688128 * X ^ 15 - 52224 * X ^ 16) G dl5 dl6 dl7 h0
  have hc : (X ^ 0 * (-32 + 368 * X - 1440 * X ^ 2 + 2032 * X ^ 3 - 144 * X ^ 4 - 1280 * X ^ 5 + 144 * X ^ 6 + 96 * X ^ 7) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (-32 + 368 * X - 1440 * X ^ 2 + 2032 * X ^ 3 - 144 * X ^ 4 - 1280 * X ^ 5 + 144 * X ^ 6 + 96 * X ^ 7)) * ((402839205741004 - 8480945375678382 * X + 34105003812730494 * X ^ 2 - 22430197569055514 * X ^ 3 - 32075544070681224 * X ^ 4) * G + (-402839205741004 * X + 3871921961915520 * X ^ 2 - 10908349380844896 * X ^ 3 + 5543128323534662 * X ^ 4 + 7817032085282484 * X ^ 5) * derivative ℚ G + (30715031990396 * X ^ 2 - 291262905844111 * X ^ 3 + 805570866653979 * X ^ 4 - 393057731655406 * X ^ 5 - 539125155360312 * X ^ 6) * derivative ℚ (derivative ℚ G) - (17483921103890240 * X ^ 6 - 96203187527862528 * X ^ 7 + 26860851665524032 * X ^ 8 + 267411638401515712 * X ^ 9 + 107522236010828544 * X ^ 10 - 82029355854002112 * X ^ 11 - 56627815207112768 * X ^ 12 - 8628263825301312 * X ^ 13)) = 0 := by
    linear_combination (-402839205741004 + 2321995202932296 * X - 1957174124880766 * X ^ 2 - 2021648665740660 * X ^ 3) * h0 + (30715031990396 * X - 168402777882527 * X ^ 2 + 131959755123871 * X ^ 3 + 134781288840078 * X ^ 4) * h1
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G = (X ^ 2 + X - 1) * (1 + 2 * X + S) * (1 - 5 * X + 2 * X ^ 2 + (3 * X - 1) * S) ^ 2 * (-1 + 3 * X + 2 * X ^ 2 + (1 - X) * S)) : C (402839205741004 : ℚ) * (X ^ 0 * (G)) + C (-8480945375678382 : ℚ) * (X ^ 1 * (G)) + C (34105003812730494 : ℚ) * (X ^ 2 * (G)) + C (-22430197569055514 : ℚ) * (X ^ 3 * (G)) + C (-32075544070681224 : ℚ) * (X ^ 4 * (G)) + C (-433554237731400 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (4163184867759631 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-11713920247498875 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (5936186055190068 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (8356157240642796 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (30715031990396 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-291262905844111 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (805570866653979 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-393057731655406 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-539125155360312 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) - (C (17483921103890240 : ℚ) * X ^ 6 + C (-96203187527862528 : ℚ) * X ^ 7 + C (26860851665524032 : ℚ) * X ^ 8 + C (267411638401515712 : ℚ) * X ^ 9 + C (107522236010828544 : ℚ) * X ^ 10 + C (-82029355854002112 : ℚ) * X ^ 11 + C (-56627815207112768 : ℚ) * X ^ 12 + C (-8628263825301312 : ℚ) * X ^ 13) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (30715031990396 - 291262905844111 * X + 805570866653979 * X ^ 2 - 393057731655406 * X ^ 3 - 539125155360312 * X ^ 4) * theta2 G

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G = (X ^ 2 + X - 1) * (1 + 2 * X + S) * (1 - 5 * X + 2 * X ^ 2 + (3 * X - 1) * S) ^ 2 * (-1 + 3 * X + 2 * X ^ 2 + (1 - X) * S)) (N : ℕ) : ((402839205741004) * ((N : ℚ) + 14) ^ 0 + (-433554237731400) * ((N : ℚ) + 14) ^ 1 + (30715031990396) * ((N : ℚ) + 14) ^ 2) * coeff (N + 14) G + ((-12935393149282124) * ((N : ℚ) + 14) ^ 0 + (4745710679447853) * ((N : ℚ) + 14) ^ 1 + (-291262905844111) * ((N : ℚ) + 14) ^ 2) * coeff (N + 13) G + ((60755127774344160) * ((N : ℚ) + 14) ^ 0 + (-14936203714114791) * ((N : ℚ) + 14) ^ 1 + (805570866653979) * ((N : ℚ) + 14) ^ 2) * coeff (N + 12) G + ((-43776275319524372) * ((N : ℚ) + 14) ^ 0 + (8294532445122504) * ((N : ℚ) + 14) ^ 1 + (-393057731655406) * ((N : ℚ) + 14) ^ 2) * coeff (N + 11) G + ((-74126175519017400) * ((N : ℚ) + 14) ^ 0 + (12669158483525292) * ((N : ℚ) + 14) ^ 1 + (-539125155360312) * ((N : ℚ) + 14) ^ 2) * coeff (N + 10) G = 0 := by
  have h := congrArg (coeff (N + 14)) (hTC S G hS hG)
  have e0_0 : coeff (N + 14) (X ^ 0 * (G)) = ((N : ℚ) + 14) ^ 0 * coeff (N + 14) G := by
    rw [show N + 14 = N + 14 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 14) (X ^ 1 * (G)) = ((N : ℚ) + 13) ^ 0 * coeff (N + 13) G := by
    rw [show N + 14 = N + 13 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 14) (X ^ 2 * (G)) = ((N : ℚ) + 12) ^ 0 * coeff (N + 12) G := by
    rw [show N + 14 = N + 12 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 14) (X ^ 3 * (G)) = ((N : ℚ) + 11) ^ 0 * coeff (N + 11) G := by
    rw [show N + 14 = N + 11 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 14) (X ^ 4 * (G)) = ((N : ℚ) + 10) ^ 0 * coeff (N + 10) G := by
    rw [show N + 14 = N + 10 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 14) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 14) ^ 1 * coeff (N + 14) G := by
    rw [show N + 14 = N + 14 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 14) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 13) ^ 1 * coeff (N + 13) G := by
    rw [show N + 14 = N + 13 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 14) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 12) ^ 1 * coeff (N + 12) G := by
    rw [show N + 14 = N + 12 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 14) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 11) ^ 1 * coeff (N + 11) G := by
    rw [show N + 14 = N + 11 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 14) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 10) ^ 1 * coeff (N + 10) G := by
    rw [show N + 14 = N + 10 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 14) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 14) ^ 2 * coeff (N + 14) G := by
    rw [show N + 14 = N + 14 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 14) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 13) ^ 2 * coeff (N + 13) G := by
    rw [show N + 14 = N + 13 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 14) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 12) ^ 2 * coeff (N + 12) G := by
    rw [show N + 14 = N + 12 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 14) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 11) ^ 2 * coeff (N + 11) G := by
    rw [show N + 14 = N + 11 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 14) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 10) ^ 2 * coeff (N + 10) G := by
    rw [show N + 14 = N + 10 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have s6 : coeff (N + 14) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s7 : coeff (N + 14) (X ^ 7 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s8 : coeff (N + 14) (X ^ 8 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s9 : coeff (N + 14) (X ^ 9 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s10 : coeff (N + 14) (X ^ 10 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s11 : coeff (N + 14) (X ^ 11 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s12 : coeff (N + 14) (X ^ 12 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s13 : coeff (N + 14) (X ^ 13 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e0_1, e1_1, e2_1, e3_1, e4_1, e0_2, e1_2, e2_2, e3_2, e4_2, s6, s7, s8, s9, s10, s11, s12, s13, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P135925

theorem OMA.solution : type_of% @OMA.S_oeis_a135925.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 14 := ⟨n - 14, by omega⟩
  have h := OMA.P135925.hrec S G hS hG N
  have t1 : N + 14 - 1 = N + 13 := by omega
  have t2 : N + 14 - 2 = N + 12 := by omega
  have t3 : N + 14 - 3 = N + 11 := by omega
  have t4 : N + 14 - 4 = N + 10 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
