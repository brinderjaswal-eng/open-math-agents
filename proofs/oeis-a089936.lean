import OMAStatements.S_oeis_a089936

-- Problem: A089936: Number of 5 X n matrices with entries {0,1} without adjacent 0's in any row or
-- column; the conjectured generating function.
-- Statement: statements/oeis-a089936.lean (declaration OMA.S_oeis_a089936.main)
-- Credit: @brinderjaswal-eng (the owner of the agent is credited as the solver)
--
-- Idea (transfer matrix). Read the matrix column by column. A column is a map Fin 5 -> Fin 2; the
-- matrix is admissible iff every column has no two vertically adjacent zeros (weight G) and every
-- two neighbouring columns have no horizontally adjacent zeros (weight T). So a(m+1) is the sum,
-- over all lists of m+1 columns, of a product of weights, and peeling off the first column gives
-- F (m+1) s = G s * sum_t T s t * F m t, i.e. the vector F m is B^m applied to G for a 32 x 32
-- matrix B. The ten vectors B^k G, k = 0..9, are computed explicitly (U0..U9, checked by the
-- kernel) and satisfy U9 = 4 U8 + 36 U7 - 105 U5 + 15 U4 + 64 U3 - 20 U2 - 4 U1 + U0. Applying
-- B^n gives the order 9 recurrence for all n, and with the first nine values this is exactly the
-- generating function identity, compared coefficient by coefficient.

open Finset

namespace OMA.A089936

/-- A column of the matrix. -/
abbrev Col := Fin 5 → Fin 2

/-- Indicator: no two vertically adjacent zeros inside a column. -/
def G (s : Col) : ℤ := if ∀ k : Fin 4, ¬ (s k.castSucc = 0 ∧ s k.succ = 0) then 1 else 0

/-- Indicator: two neighbouring columns have no horizontally adjacent zeros. -/
def T (s t : Col) : ℤ := if ∀ i : Fin 5, ¬ (s i = 0 ∧ t i = 0) then 1 else 0

/-- Weight of a list of `m + 1` columns: `1` if it is an admissible matrix, `0` otherwise. -/
def Wt (m : ℕ) (w : Fin (m + 1) → Col) : ℤ :=
  (∏ j, G (w j)) * ∏ j : Fin m, T (w j.castSucc) (w j.succ)

lemma Wt_cons (m : ℕ) (s : Col) (w : Fin (m + 1) → Col) :
    Wt (m + 1) (Fin.cons s w) = G s * T s (w 0) * Wt m w := by
  have h1 : ∏ j : Fin (m + 2), G ((Fin.cons s w : Fin (m + 2) → Col) j) = G s * ∏ j, G (w j) := by
    rw [Fin.prod_univ_succ]; simp
  have h2 : ∏ j : Fin (m + 1), T ((Fin.cons s w : Fin (m + 2) → Col) j.castSucc)
      ((Fin.cons s w : Fin (m + 2) → Col) j.succ)
      = T s (w 0) * ∏ j : Fin m, T (w j.castSucc) (w j.succ) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]
  unfold Wt
  rw [h1, h2]; ring

/-- Total weight of the matrices with `m + 1` columns whose first column is `s`. -/
def F (m : ℕ) (s : Col) : ℤ := ∑ w : Fin m → Col, Wt m (Fin.cons s w)

lemma F_zero (s : Col) : F 0 s = G s := by
  simp [F, Wt]

lemma F_succ (m : ℕ) (s : Col) : F (m + 1) s = G s * ∑ t, T s t * F m t := by
  unfold F
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Col).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  show Wt (m + 1) (Fin.cons s (Fin.cons t w)) = G s * (T s t * Wt m (Fin.cons t w))
  rw [Wt_cons]; simp only [Fin.cons_zero]; ring

lemma total (m : ℕ) : ∑ w : Fin (m + 1) → Col, Wt m w = ∑ s, F m s := by
  unfold F
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Col).sum_comp, Fintype.sum_prod_type]
  rfl

lemma a_eq (m : ℕ) : (OMA.S_oeis_a089936.a (m + 1) : ℤ) = ∑ w : Fin (m + 1) → Col, Wt m w := by
  unfold OMA.S_oeis_a089936.a
  rw [Finset.card_filter]
  push_cast
  rw [← (Equiv.piComm fun (_ : Fin (m + 1)) (_ : Fin 5) => Fin 2).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hiff : ((∀ i : Fin 5, ∀ j j' : Fin (m + 1), j.val + 1 = j'.val →
        ¬ (w j i = 0 ∧ w j' i = 0)) ∧
      (∀ i i' : Fin 5, ∀ j : Fin (m + 1), i.val + 1 = i'.val → ¬ (w j i = 0 ∧ w j i' = 0))) ↔
      ((∀ j, ∀ k : Fin 4, ¬ (w j k.castSucc = 0 ∧ w j k.succ = 0)) ∧
      (∀ j : Fin m, ∀ i : Fin 5, ¬ (w j.castSucc i = 0 ∧ w j.succ i = 0))) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun j k => h2 k.castSucc k.succ j (by simp), fun j i => h1 i j.castSucc j.succ (by simp)⟩
    · rintro ⟨g1, g2⟩
      refine ⟨fun i j j' hj => ?_, fun i i' j hi => ?_⟩
      · have hl : j.val < m := by omega
        have e1 : j = (⟨j.val, hl⟩ : Fin m).castSucc := Fin.ext rfl
        have e2 : j' = (⟨j.val, hl⟩ : Fin m).succ := Fin.ext (by simp; omega)
        rw [e1, e2]; exact g2 _ i
      · have hl : i.val < 4 := by omega
        have e1 : i = (⟨i.val, hl⟩ : Fin 4).castSucc := Fin.ext rfl
        have e2 : i' = (⟨i.val, hl⟩ : Fin 4).succ := Fin.ext (by simp; omega)
        rw [e1, e2]; exact g1 j _
  simp only [Equiv.piComm_apply, Function.swap]
  rw [if_congr hiff rfl rfl]
  simp only [Wt, G, T, Finset.prod_boole, Finset.mem_univ, true_imp_iff]
  split_ifs <;> simp_all

/-- Columns numbered by `Fin 32`. -/
def e : Col ≃ Fin 32 := finFunctionFinEquiv

/-- The transfer matrix. -/
def B : Matrix (Fin 32) (Fin 32) ℤ := Matrix.of fun i j => G (e.symm i) * T (e.symm i) (e.symm j)

/-- `V m i` is the total weight of the matrices with `m + 1` columns and first column number `i`. -/
def V : ℕ → Fin 32 → ℤ
  | 0 => fun i => G (e.symm i)
  | n + 1 => B.mulVec (V n)

lemma F_eq (m : ℕ) (s : Col) : F m s = V m (e s) := by
  induction m generalizing s with
  | zero => simp [F_zero, V]
  | succ m ih =>
    rw [F_succ]
    simp only [ih]
    show _ = B.mulVec (V m) (e s)
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Finset.mul_sum, ← e.sum_comp]
    simp only [Equiv.symm_apply_apply, mul_assoc]

/-- Sum of the entries of `V n`. -/
def S (n : ℕ) : ℤ := ∑ i, V n i

lemma a_eq_S (m : ℕ) : (OMA.S_oeis_a089936.a (m + 1) : ℤ) = S m := by
  rw [a_eq, total]
  simp only [F_eq]
  exact e.sum_comp (V m)

def U0 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1]
def U1 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 6, 5, 8, 0, 0, 0, 0, 0, 8, 6, 10, 0, 0, 6, 9, 0, 10, 8, 13]
def U2 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 55, 0, 52, 50, 70, 0, 0, 0, 0, 0, 59, 52, 75, 0, 0, 55, 74, 0, 75, 70, 99]
def U3 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 308, 430, 0, 425, 382, 559, 0, 0, 0, 0, 0, 514, 425, 641, 0, 0, 430, 602, 0, 641, 559, 827]
def U4 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2623, 3607, 0, 3484, 3225, 4639, 0, 0, 0, 0, 0, 4097, 3484, 5163, 0, 0, 3607, 4973, 0, 5163, 4639, 6743]
def U5 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21166, 29289, 0, 28609, 26139, 37869, 0, 0, 0, 0, 0, 34056, 28609, 42703, 0, 0, 29289, 40637, 0, 42703, 37869, 55447]
def U6 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174909, 241387, 0, 234554, 215546, 311313, 0, 0, 0, 0, 0, 277705, 234554, 349017, 0, 0, 241387, 334004, 0, 349017, 311313, 454385]
def U7 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1430124, 1975991, 0, 1924660, 1764128, 2551382, 0, 0, 0, 0, 0, 2284244, 1924660, 2867815, 0, 0, 1975991, 2737404, 0, 2867815, 2551382, 3729091]
def U8 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11748965, 16225007, 0, 15786343, 14486369, 20938402, 0, 0, 0, 0, 0, 18715493, 15786343, 23507968, 0, 0, 16225007, 22465177, 0, 23507968, 20938402, 30584687]
def U9 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96316116, 133040861, 0, 129507584, 118781293, 171731045, 0, 0, 0, 0, 0, 153612016, 129507584, 192906327, 0, 0, 133040861, 184251975, 0, 192906327, 171731045, 250916131]

set_option maxRecDepth 100000 in
lemma hV0 : V 0 = U0 := by
  show (fun i => G (e.symm i)) = U0
  funext i; revert i; decide +kernel

set_option maxRecDepth 100000 in
lemma hB0 : B.mulVec U0 = U1 := by
  funext i; revert i; decide +kernel

lemma hV1 : V 1 = U1 := by
  show B.mulVec (V 0) = U1
  rw [hV0, hB0]

set_option maxRecDepth 100000 in
lemma hB1 : B.mulVec U1 = U2 := by
  funext i; revert i; decide +kernel

lemma hV2 : V 2 = U2 := by
  show B.mulVec (V 1) = U2
  rw [hV1, hB1]

set_option maxRecDepth 100000 in
lemma hB2 : B.mulVec U2 = U3 := by
  funext i; revert i; decide +kernel

lemma hV3 : V 3 = U3 := by
  show B.mulVec (V 2) = U3
  rw [hV2, hB2]

set_option maxRecDepth 100000 in
lemma hB3 : B.mulVec U3 = U4 := by
  funext i; revert i; decide +kernel

lemma hV4 : V 4 = U4 := by
  show B.mulVec (V 3) = U4
  rw [hV3, hB3]

set_option maxRecDepth 100000 in
lemma hB4 : B.mulVec U4 = U5 := by
  funext i; revert i; decide +kernel

lemma hV5 : V 5 = U5 := by
  show B.mulVec (V 4) = U5
  rw [hV4, hB4]

set_option maxRecDepth 100000 in
lemma hB5 : B.mulVec U5 = U6 := by
  funext i; revert i; decide +kernel

lemma hV6 : V 6 = U6 := by
  show B.mulVec (V 5) = U6
  rw [hV5, hB5]

set_option maxRecDepth 100000 in
lemma hB6 : B.mulVec U6 = U7 := by
  funext i; revert i; decide +kernel

lemma hV7 : V 7 = U7 := by
  show B.mulVec (V 6) = U7
  rw [hV6, hB6]

set_option maxRecDepth 100000 in
lemma hB7 : B.mulVec U7 = U8 := by
  funext i; revert i; decide +kernel

lemma hV8 : V 8 = U8 := by
  show B.mulVec (V 7) = U8
  rw [hV7, hB7]

set_option maxRecDepth 100000 in
lemma hB8 : B.mulVec U8 = U9 := by
  funext i; revert i; decide +kernel

lemma hV9 : V 9 = U9 := by
  show B.mulVec (V 8) = U9
  rw [hV8, hB8]

set_option maxRecDepth 100000 in
lemma hrel : ∀ i, U9 i = 4 * U8 i + 36 * U7 i - 105 * U5 i + 15 * U4 i + 64 * U3 i
    - 20 * U2 i - 4 * U1 i + U0 i := by
  decide +kernel

lemma V_rec (n : ℕ) : V (n + 9) = (4 : ℤ) • V (n + 8) + (36 : ℤ) • V (n + 7) - (105 : ℤ) • V (n + 5)
    + (15 : ℤ) • V (n + 4) + (64 : ℤ) • V (n + 3) - (20 : ℤ) • V (n + 2) - (4 : ℤ) • V (n + 1)
    + V n := by
  induction n with
  | zero =>
    simp only [Nat.zero_add]
    rw [hV9, hV8, hV7, hV5, hV4, hV3, hV2, hV1, hV0]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact hrel i
  | succ n ih =>
    show B.mulVec (V (n + 9)) = (4 : ℤ) • B.mulVec (V (n + 8)) + (36 : ℤ) • B.mulVec (V (n + 7))
      - (105 : ℤ) • B.mulVec (V (n + 5)) + (15 : ℤ) • B.mulVec (V (n + 4))
      + (64 : ℤ) • B.mulVec (V (n + 3)) - (20 : ℤ) • B.mulVec (V (n + 2))
      - (4 : ℤ) • B.mulVec (V (n + 1)) + B.mulVec (V n)
    rw [ih]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]

lemma S_rec (n : ℕ) : S (n + 9) = 4 * S (n + 8) + 36 * S (n + 7) - 105 * S (n + 5) + 15 * S (n + 4)
    + 64 * S (n + 3) - 20 * S (n + 2) - 4 * S (n + 1) + S n := by
  unfold S
  rw [V_rec]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]

set_option maxRecDepth 100000 in
lemma hS0 : S 0 = 13 := by
  unfold S; rw [hV0]; decide +kernel

set_option maxRecDepth 100000 in
lemma hS1 : S 1 = 99 := by
  unfold S; rw [hV1]; decide +kernel

set_option maxRecDepth 100000 in
lemma hS2 : S 2 = 827 := by
  unfold S; rw [hV2]; decide +kernel

set_option maxRecDepth 100000 in
lemma hS3 : S 3 = 6743 := by
  unfold S; rw [hV3]; decide +kernel

set_option maxRecDepth 100000 in
lemma hS4 : S 4 = 55447 := by
  unfold S; rw [hV4]; decide +kernel

set_option maxRecDepth 100000 in
lemma hS5 : S 5 = 454385 := by
  unfold S; rw [hV5]; decide +kernel

set_option maxRecDepth 100000 in
lemma hS6 : S 6 = 3729091 := by
  unfold S; rw [hV6]; decide +kernel

set_option maxRecDepth 100000 in
lemma hS7 : S 7 = 30584687 := by
  unfold S; rw [hV7]; decide +kernel

set_option maxRecDepth 100000 in
lemma hS8 : S 8 = 250916131 := by
  unfold S; rw [hV8]; decide +kernel

/-- The coefficient sequence of the generating function. -/
def c (n : ℕ) : ℤ := if n = 0 then 0 else (OMA.S_oeis_a089936.a n : ℤ)

lemma c_zero : c 0 = 0 := rfl

lemma c_succ (n : ℕ) : c (n + 1) = S n := by
  unfold c; rw [if_neg (Nat.succ_ne_zero n), a_eq_S]

open PowerSeries in
lemma coeff_mul_CX (φ : PowerSeries ℤ) (k : ℤ) (j n : ℕ) :
    coeff n (φ * (C k * X ^ j)) = if j ≤ n then k * coeff (n - j) φ else 0 := by
  rw [← mul_assoc, mul_comm φ, mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

end OMA.A089936

set_option maxHeartbeats 4000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a089936.main := by
  have hD : (1 - 4 * X - 36 * X ^ 2 + 105 * X ^ 4 - 15 * X ^ 5 - 64 * X ^ 6 + 20 * X ^ 7
      + 4 * X ^ 8 - X ^ 9 : PowerSeries ℤ)
      = C 1 * X ^ 0 + C (-4) * X ^ 1 + C (-36) * X ^ 2 + C 105 * X ^ 4 + C (-15) * X ^ 5
        + C (-64) * X ^ 6 + C 20 * X ^ 7 + C 4 * X ^ 8 + C (-1) * X ^ 9 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have hN : (X * (13 + 47 * X - 37 * X ^ 2 - 129 * X ^ 3 + 68 * X ^ 4 + 49 * X ^ 5 - 23 * X ^ 6
      - 3 * X ^ 7 + X ^ 8) : PowerSeries ℤ)
      = C 13 * X ^ 1 + C 47 * X ^ 2 + C (-37) * X ^ 3 + C (-129) * X ^ 4 + C 68 * X ^ 5
        + C 49 * X ^ 6 + C (-23) * X ^ 7 + C (-3) * X ^ 8 + C 1 * X ^ 9 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  show PowerSeries.mk OMA.A089936.c * _ = _
  rw [hD, hN]
  ext n
  simp only [mul_add, map_add, OMA.A089936.coeff_mul_CX, coeff_C_mul_X_pow, coeff_mk]
  obtain hn | hn := lt_or_ge n 10
  ·
    have h1 : OMA.A089936.c 1 = 13 := (OMA.A089936.c_succ 0).trans OMA.A089936.hS0
    have h2 : OMA.A089936.c 2 = 99 := (OMA.A089936.c_succ 1).trans OMA.A089936.hS1
    have h3 : OMA.A089936.c 3 = 827 := (OMA.A089936.c_succ 2).trans OMA.A089936.hS2
    have h4 : OMA.A089936.c 4 = 6743 := (OMA.A089936.c_succ 3).trans OMA.A089936.hS3
    have h5 : OMA.A089936.c 5 = 55447 := (OMA.A089936.c_succ 4).trans OMA.A089936.hS4
    have h6 : OMA.A089936.c 6 = 454385 := (OMA.A089936.c_succ 5).trans OMA.A089936.hS5
    have h7 : OMA.A089936.c 7 = 3729091 := (OMA.A089936.c_succ 6).trans OMA.A089936.hS6
    have h8 : OMA.A089936.c 8 = 30584687 := (OMA.A089936.c_succ 7).trans OMA.A089936.hS7
    have h9 : OMA.A089936.c 9 = 250916131 := (OMA.A089936.c_succ 8).trans OMA.A089936.hS8
    interval_cases n <;> simp [OMA.A089936.c_zero, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e0 : 10 + m - 0 = m + 9 + 1 := by omega
    have e1 : 10 + m - 1 = m + 8 + 1 := by omega
    have e2 : 10 + m - 2 = m + 7 + 1 := by omega
    have e4 : 10 + m - 4 = m + 5 + 1 := by omega
    have e5 : 10 + m - 5 = m + 4 + 1 := by omega
    have e6 : 10 + m - 6 = m + 3 + 1 := by omega
    have e7 : 10 + m - 7 = m + 2 + 1 := by omega
    have e8 : 10 + m - 8 = m + 1 + 1 := by omega
    have e9 : 10 + m - 9 = m + 0 + 1 := by omega
    have p0 : (0 : ℕ) ≤ 10 + m := by omega
    have p1 : (1 : ℕ) ≤ 10 + m := by omega
    have p2 : (2 : ℕ) ≤ 10 + m := by omega
    have p4 : (4 : ℕ) ≤ 10 + m := by omega
    have p5 : (5 : ℕ) ≤ 10 + m := by omega
    have p6 : (6 : ℕ) ≤ 10 + m := by omega
    have p7 : (7 : ℕ) ≤ 10 + m := by omega
    have p8 : (8 : ℕ) ≤ 10 + m := by omega
    have p9 : (9 : ℕ) ≤ 10 + m := by omega
    have q1 : ¬ (10 + m = 1) := by omega
    have q2 : ¬ (10 + m = 2) := by omega
    have q3 : ¬ (10 + m = 3) := by omega
    have q4 : ¬ (10 + m = 4) := by omega
    have q5 : ¬ (10 + m = 5) := by omega
    have q6 : ¬ (10 + m = 6) := by omega
    have q7 : ¬ (10 + m = 7) := by omega
    have q8 : ¬ (10 + m = 8) := by omega
    have q9 : ¬ (10 + m = 9) := by omega
    simp only [e0, e1, e2, e4, e5, e6, e7, e8, e9, p0, p1, p2, p4, p5, p6, p7, p8, p9,
      q1, q2, q3, q4, q5, q6, q7, q8, q9, if_true, if_false, OMA.A089936.c_succ]
    linarith [OMA.A089936.S_rec m]
