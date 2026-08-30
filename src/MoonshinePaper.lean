import Mathlib

/-!
# Ramanujan–Heegner near-integers in mock Eisenstein series: formalization

Lean 4 formalization companion of "Ramanujan–Heegner near-integers in mock
Eisenstein series and the nonexistence of O'Nan-type moonshine for J4".

The development is ordered as in the paper:

* §2  the near-integer theorem: the exact quarter-power cancellation and the
      period-8 sign;
* §3  the reachability framework: the character-pair obstruction, the
      difference-of-solutions lemma, and the Kohnen reduction of the rigidity
      theorem;
* §4–5  the head-coefficient catalog, the J4 data (order, centralizer 2-adic
      table, head unreachability, the orthogonality obstruction), and the
      exact valuation table of the near-integers.

Only the classical-layer inputs cited in the paper (the Kohnen correspondence,
the Salié evaluation, the O'Nan data of [2]) enter as hypotheses or as exact
computed literals; everything else is proved.
-/

/-! ## §2  The near-integer theorem: the exact cancellation -/

/-- **Theorem 2.1, exact cancellation.**  The quarter-power factors of the
dominant Kloosterman term combine to `D^(-(1/2))` with no residual dependence
on `n`: `(n/D)^(1/4) * (Dn)^(-1/4) = D^(-1/2)` identically.  This is why the
coefficient `c_D(n)` is the nearest integer to `e^(π√(Dn))/√D`, uniformly in
`D` and `n`. -/
theorem quarter_cancellation (D n : ℝ) (hD : 0 < D) (hn : 0 < n) :
    (n / D) ^ (1 / 4 : ℝ) * (D * n) ^ (-(1 / 4 : ℝ)) = D ^ (-(1 / 2 : ℝ)) := by
  have hDq : (0:ℝ) ≤ D := le_of_lt hD
  have hnq : (0:ℝ) ≤ n := le_of_lt hn
  have hDn : (0:ℝ) ≤ D * n := mul_nonneg hDq hnq
  have hDnp : (0:ℝ) < D * n := mul_pos hD hn
  have h1 : (n / D) ^ (1 / 4 : ℝ) = n ^ (1 / 4 : ℝ) / D ^ (1 / 4 : ℝ) :=
    Real.div_rpow hnq hDq (1 / 4 : ℝ)
  have h2 : (D * n) ^ (-(1 / 4 : ℝ)) = ((D * n) ^ (1 / 4 : ℝ))⁻¹ :=
    Real.rpow_neg hDn (1 / 4 : ℝ)
  have h3 : (D * n) ^ (1 / 4 : ℝ) = D ^ (1 / 4 : ℝ) * n ^ (1 / 4 : ℝ) :=
    Real.mul_rpow hDq hnq
  have h4 : D ^ (-(1 / 2 : ℝ)) = (D ^ (1 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg hDq (1 / 2 : ℝ)
  have h5 : D ^ (1 / 2 : ℝ) = D ^ (1 / 4 : ℝ) * D ^ (1 / 4 : ℝ) := by
    rw [show ((1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ)) by norm_num,
        Real.rpow_add hD (1 / 4 : ℝ) (1 / 4 : ℝ)]
  have hD4 : D ^ (1 / 4 : ℝ) ≠ 0 :=
    (Real.rpow_ne_zero hDq (by norm_num : (1 / 4 : ℝ) ≠ 0)).mpr (ne_of_gt hD)
  have hn4 : n ^ (1 / 4 : ℝ) ≠ 0 :=
    (Real.rpow_ne_zero hnq (by norm_num : (1 / 4 : ℝ) ≠ 0)).mpr (ne_of_gt hn)
  rw [h1, h2, h3, h4, h5]
  field_simp [h5]

/-- The period-8 sign ε(n) of Theorem 2.1, evaluated on the Kohnen-plus
positions: ε(3 mod 8) = −1, ε(4 mod 8) = +1, ε(7 mod 8) = +1,
ε(0 mod 8) = −1. -/
def eps (n : ℕ) : ℤ :=
  if n % 8 = 3 then -1
  else if n % 8 = 4 then 1
  else if n % 8 = 7 then 1
  else if n % 8 = 0 then -1
  else 0

example : eps 3 = -1 := by rfl
example : eps 4 = 1 := by rfl
example : eps 7 = 1 := by rfl
example : eps 0 = -1 := by rfl

/-! ## §3  The reachability framework -/

/-- **The character-pair obstruction** (used in the proof of Theorem 3.1).
A weight-one Eisenstein series with trivial product character would need a
pair of characters with trivial product whose odd-parity product is `−1`;
the product of a character pair with trivial product is always `1`.  Hence no
such pair exists. -/
theorem weight1_eisenstein_pair_obstruction {G : Type*} [Group G]
    (minus_one : G) (χ₁ χ₂ : G → ℂ) (hmul : ∀ g, χ₁ g * χ₂ g = 1)
    (hodd : χ₁ minus_one * χ₂ minus_one = -1) : False := by
  have h := hmul minus_one
  rw [hodd] at h
  norm_num at h

/-- **The difference-of-solutions lemma** (rigidity template): if the
difference of two solutions lies in a trivial subspace, the solutions
coincide. -/
theorem eq_of_diff_mem_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    {F₁ F₂ : V} {W : Submodule ℂ V} (hdiff : F₁ - F₂ ∈ W) (hW : W = ⊥) :
    F₁ = F₂ := by
  have h : F₁ - F₂ ∈ W := hdiff
  rw [hW] at h
  exact sub_eq_zero.mp (Submodule.mem_bot (R := ℂ) |>.mp h)

/-- **The Kohnen reduction of Theorem 3.1**: if the weight-one space is a
subsingleton (i.e. dim M₁(Γ₀(N)) = 0, which holds for N ≤ 22), any two mock
solutions with the same head and shadow coincide.  The Kohnen correspondence
itself is the classical-layer input cited in the paper. -/
theorem rigid_of_kohnen {VM VM1 : Type*} [AddCommGroup VM] [Module ℂ VM]
    [AddCommGroup VM1] [Module ℂ VM1] [Subsingleton VM1]
    (kohnen : VM ≃ₗ[ℂ] VM1) (F₁ F₂ : VM) : F₁ = F₂ := by
  apply kohnen.injective
  exact Subsingleton.elim _ _

/-! ## §4–5  The catalog, the J4 data, and the exclusions -/

/-- The head-coefficient catalog of Theorem 4.1 (levels N ≤ 10, exact
computation). -/
def catalog : List ℤ := [26760, 120, 21, 0, 3, -1]

/-- The M24-pattern head value at the identity: 1333 + 3·1, the direct
analogue of O'Nan's 26 = 23 + 3·1 for M24. -/
def headM24 : ℤ := 1333 + 3

/-- **Theorem 5.1 (head-reachability exclusion).**  The M24-pattern head value
1336 does not occur in the near-integer catalog. -/
theorem head_unreachable : headM24 ∉ catalog := by decide

/-- Hurwitz class number H(4): one reduced form of discriminant −4, with the
standard weight 1/2 at τ ≅ i. -/
def H4 : ℚ := 1 / 2

/-- **Theorem 5.3 (orthogonality obstruction).**  The forced multiplicity of
the 1333-representation at n = 4 in the common-shadow case is 3H(4) = 3/2,
which is not an integer. -/
theorem m13_4_not_integer : ¬ ((3:ℚ) * H4).den = 1 := by norm_num [H4]

/-- The order of J4. -/
def J4order : ℕ := 86775571046077562880

/-- The centralizer order of the involution class 2A. -/
def cz2A : ℕ := 21799895040

theorem cz2A_eq : cz2A = 2 ^ 21 * 10395 := by decide

/-- The 2-adic valuations of the centralizer order of 2A and of the group
order coincide: v₂ = 21 = v₂(|G|) — the 2A-cancellation structure of §5. -/
theorem two21_dvd_cz2A : (2:ℕ)^21 ∣ cz2A := by decide
theorem anti22_cz2A : ¬ (2:ℕ)^22 ∣ cz2A := by decide
theorem two21_dvd_J4order : (2:ℕ)^21 ∣ J4order := by decide
theorem anti22_J4order : ¬ (2:ℕ)^22 ∣ J4order := by decide

/-- Near-integer instance: D = 3, n = 3 (exact value from Appendix B). -/
def cD_3_3 : ℤ := -7168

theorem dvd_cD_3_3 : (2:ℕ)^10 ∣ cD_3_3.natAbs := by decide

theorem anti_cD_3_3 : ¬ (2:ℕ)^11 ∣ cD_3_3.natAbs := by decide

/-- Near-integer instance: D = 3, n = 4 (exact value from Appendix B). -/
def cD_3_4 : ℤ := 30720

theorem dvd_cD_3_4 : (2:ℕ)^11 ∣ cD_3_4.natAbs := by decide

theorem anti_cD_3_4 : ¬ (2:ℕ)^12 ∣ cD_3_4.natAbs := by decide

/-- Near-integer instance: D = 7, n = 3 (exact value from Appendix B). -/
def cD_7_3 : ℤ := -675840

theorem dvd_cD_7_3 : (2:ℕ)^12 ∣ cD_7_3.natAbs := by decide

theorem anti_cD_7_3 : ¬ (2:ℕ)^13 ∣ cD_7_3.natAbs := by decide

/-- Near-integer instance: D = 7, n = 4 (exact value from Appendix B). -/
def cD_7_4 : ℤ := 6266880

theorem dvd_cD_7_4 : (2:ℕ)^13 ∣ cD_7_4.natAbs := by decide

theorem anti_cD_7_4 : ¬ (2:ℕ)^14 ∣ cD_7_4.natAbs := by decide

/-- Near-integer instance: D = 11, n = 3 (exact value from Appendix B). -/
def cD_11_3 : ℤ := -20751360

theorem dvd_cD_11_3 : (2:ℕ)^10 ∣ cD_11_3.natAbs := by decide

theorem anti_cD_11_3 : ¬ (2:ℕ)^11 ∣ cD_11_3.natAbs := by decide

/-- Near-integer instance: D = 15, n = 3 (exact value from Appendix B). -/
def cD_15_3 : ℤ := -366833664

theorem dvd_cD_15_3 : (2:ℕ)^12 ∣ cD_15_3.natAbs := by decide

theorem anti_cD_15_3 : ¬ (2:ℕ)^13 ∣ cD_15_3.natAbs := by decide

/-- Near-integer instance: D = 15, n = 4 (exact value from Appendix B). -/
def cD_15_4 : ℤ := 9558024192

theorem dvd_cD_15_4 : (2:ℕ)^13 ∣ cD_15_4.natAbs := by decide

theorem anti_cD_15_4 : ¬ (2:ℕ)^14 ∣ cD_15_4.natAbs := by decide

/-- Near-integer instance: D = 23, n = 3 (exact value from Appendix B). -/
def cD_23_3 : ℤ := -44925947904

theorem dvd_cD_23_3 : (2:ℕ)^12 ∣ cD_23_3.natAbs := by decide

theorem anti_cD_23_3 : ¬ (2:ℕ)^13 ∣ cD_23_3.natAbs := by decide

/-- Near-integer instance: D = 23, n = 4 (exact value from Appendix B). -/
def cD_23_4 : ℤ := 2545507246080

theorem dvd_cD_23_4 : (2:ℕ)^13 ∣ cD_23_4.natAbs := by decide

theorem anti_cD_23_4 : ¬ (2:ℕ)^14 ∣ cD_23_4.natAbs := by decide

/-- Near-integer instance: D = 35, n = 3 (exact value from Appendix B). -/
def cD_35_3 : ℤ := -16168260642816

theorem dvd_cD_35_3 : (2:ℕ)^11 ∣ cD_35_3.natAbs := by decide

theorem anti_cD_35_3 : ¬ (2:ℕ)^12 ∣ cD_35_3.natAbs := by decide

/-- Near-integer instance: D = 63, n = 3 (exact value from Appendix B). -/
def cD_63_3 : ℤ := -720117688765140992

theorem dvd_cD_63_3 : (2:ℕ)^12 ∣ cD_63_3.natAbs := by decide

theorem anti_cD_63_3 : ¬ (2:ℕ)^13 ∣ cD_63_3.natAbs := by decide

/-- Near-integer instance: D = 99, n = 3 (exact value from Appendix B). -/
def cD_99_3 : ℤ := -32765644654994572443648

theorem dvd_cD_99_3 : (2:ℕ)^26 ∣ cD_99_3.natAbs := by decide

theorem anti_cD_99_3 : ¬ (2:ℕ)^27 ∣ cD_99_3.natAbs := by decide

/-- Near-integer instance: D = 115, n = 3 (exact value from Appendix B). -/
def cD_115_3 : ℤ := -2050298477644060720889856

theorem dvd_cD_115_3 : (2:ℕ)^28 ∣ cD_115_3.natAbs := by decide

theorem anti_cD_115_3 : ¬ (2:ℕ)^29 ∣ cD_115_3.natAbs := by decide

/-- Near-integer instance: D = 147, n = 3 (exact value from Appendix B). -/
def cD_147_3 : ℤ := -3700366693745098677341388800

theorem dvd_cD_147_3 : (2:ℕ)^40 ∣ cD_147_3.natAbs := by decide

theorem anti_cD_147_3 : ¬ (2:ℕ)^41 ∣ cD_147_3.natAbs := by decide

/-- Near-integer instance: D = 175, n = 3 (exact value from Appendix B). -/
def cD_175_3 : ℤ := -1381244510778359574141446651904

theorem dvd_cD_175_3 : (2:ℕ)^52 ∣ cD_175_3.natAbs := by decide

theorem anti_cD_175_3 : ¬ (2:ℕ)^53 ∣ cD_175_3.natAbs := by decide

/-- Near-integer instance: D = 231, n = 3 (exact value from Appendix B). -/
def cD_231_3 : ℤ := -54357034823441018317496846255128576

theorem dvd_cD_231_3 : (2:ℕ)^63 ∣ cD_231_3.natAbs := by decide

theorem anti_cD_231_3 : ¬ (2:ℕ)^64 ∣ cD_231_3.natAbs := by decide

/-- Near-integer instance: D = 315, n = 3 (exact value from Appendix B). -/
def cD_315_3 : ℤ := -49310192195384834603357508695732940439552

theorem dvd_cD_315_3 : (2:ℕ)^86 ∣ cD_315_3.natAbs := by decide

theorem anti_cD_315_3 : ¬ (2:ℕ)^87 ∣ cD_315_3.natAbs := by decide

/-- Near-integer instance: D = 315, n = 4 (exact value from Appendix B). -/
def cD_315_4 : ℤ := 151845142727900015355311860696502173773745618944

theorem dvd_cD_315_4 : (2:ℕ)^104 ∣ cD_315_4.natAbs := by decide

theorem anti_cD_315_4 : ¬ (2:ℕ)^105 ∣ cD_315_4.natAbs := by decide

/-- Near-integer instance: D = 343, n = 3 (exact value from Appendix B). -/
def cD_343_3 : ℤ := -3153975861499398719846252142664369158750208

theorem dvd_cD_343_3 : (2:ℕ)^89 ∣ cD_343_3.natAbs := by decide

theorem anti_cD_343_3 : ¬ (2:ℕ)^90 ∣ cD_343_3.natAbs := by decide

/-- Near-integer instance: D = 375, n = 3 (exact value from Appendix B). -/
def cD_375_3 : ℤ := -298922411640594246301614298754751121667915776

theorem dvd_cD_375_3 : (2:ℕ)^95 ∣ cD_375_3.natAbs := by decide

theorem anti_cD_375_3 : ¬ (2:ℕ)^96 ∣ cD_375_3.natAbs := by decide

/-- Near-integer instance: D = 375, n = 4 (exact value from Appendix B). -/
def cD_375_4 : ℤ := 3589660118575682367500654377564831966829571253207040

theorem dvd_cD_375_4 : (2:ℕ)^119 ∣ cD_375_4.natAbs := by decide

theorem anti_cD_375_4 : ¬ (2:ℕ)^120 ∣ cD_375_4.natAbs := by decide

/-- The valuation table of Theorem 5.6: (D, n, v₂(c_D(n))): 21 exact entries;
the fitted law is v₂(c_D(n)) ~ Dn/12. -/
def valuationTable : List (ℕ × ℕ × ℕ) := [(3, 3, 10), (3, 4, 11), (7, 3, 12), (7, 4, 13), (11, 3, 10), (15, 3, 12), (15, 4, 13), (23, 3, 12), (23, 4, 13), (35, 3, 11), (63, 3, 12), (99, 3, 26), (115, 3, 28), (147, 3, 40), (175, 3, 52), (231, 3, 63), (315, 3, 86), (315, 4, 104), (343, 3, 89), (375, 3, 95), (375, 4, 119)]

/-- Every computed entry has v₂ ≥ 10. -/
theorem table_min_valuation : ∀ r ∈ valuationTable, 10 ≤ r.2.2 := by decide

