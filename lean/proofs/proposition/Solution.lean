import Target

open MonoidAlgebra

private theorem Sixth.mono_mul (a b c i j k : ℕ) :
    mono a b c * mono i j k = mono (a + i) (b + j) (c + k) := by
  apply WithZero.coe_inj.mpr
  change ![a, b, c] + ![i, j, k] = (![a + i, b + j, c + k] : Fin 3 → ℕ)
  funext t
  fin_cases t <;> rfl

private def Sixth.label (a b c : ℕ) : ℕ :=
  if a + b + c > 6 then 0
  else if a + b + c = 6 then
    if 0 < a ∧ 0 < b ∧ 0 < c then 0
    else if 0 < a ∧ c = 0 then 1
    else if 0 < b ∧ a = 0 then 2
    else 3
  else if a = 1 ∧ b = 0 ∧ c = 0 then 4 else 5

private def Sixth.color : FM → ℕ :=
  WithZero.recZeroCoe 0 (fun t => Sixth.label (t.toAdd 0) (t.toAdd 1) (t.toAdd 2))

private theorem Sixth.color_mono (a b c : ℕ) : Sixth.color (mono a b c) = Sixth.label a b c :=
  rfl

private theorem Sixth.color_zero : Sixth.color 0 = 0 := rfl

private def Sixth.congruence : Con FM where
  r p q := ∀ t, Sixth.color (p * t) = Sixth.color (q * t)
  iseqv := ⟨fun _ _ => rfl, fun h t => (h t).symm, fun h₁ h₂ t => (h₁ t).trans (h₂ t)⟩
  mul' := by
    intro a b c d h₁ h₂ t
    calc
      _ = Sixth.color (a * (c * t)) := by rw [mul_assoc]
      _ = Sixth.color (b * (c * t)) := h₁ _
      _ = Sixth.color (c * (b * t)) := by rw [mul_left_comm]
      _ = Sixth.color (d * (b * t)) := h₂ _
      _ = _ := by rw [mul_left_comm, mul_assoc]

private theorem Sixth.respects : conGen rel ≤ Sixth.congruence := by
  apply Con.conGen_le.mpr
  intro p q hp t
  induction t using WithZero.recZeroCoe with
  | zero => simp
  | coe t =>
    let i := t.toAdd 0
    let j := t.toAdd 1
    let k := t.toAdd 2
    have ht : (t : FM) = mono i j k := by
      apply WithZero.coe_inj.mpr
      change t.toAdd = (![i, j, k] : Fin 3 → ℕ)
      funext x
      fin_cases x <;> rfl
    rw [ht]
    rcases hp with ⟨a, b, ha, hab, rfl, rfl⟩ |
      ⟨b, c, hb, hbc, rfl, rfl⟩ | ⟨a, c, hc, hac, rfl, rfl⟩ |
      ⟨a, b, c, ha, hb, hc, habc, rfl, rfl⟩ | ⟨a, b, c, habc, rfl, rfl⟩
    all_goals simp only [Sixth.mono_mul, zero_mul, Sixth.color_mono, Sixth.color_zero, zero_add]
    all_goals
      by_cases h : i + j + k = 0
      · have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        have hk : k = 0 := by omega
        simp only [Sixth.label, hi, hj, hk, Nat.add_zero, Nat.zero_add]
        split_ifs <;> simp_all
      · simp (disch := omega) only [Sixth.label, ite_eq_left]

private theorem Sixth.separates {p q : FM} (h : Sixth.color p ≠ Sixth.color q) : toQ p ≠ toQ q := by
  intro he
  have hr : conGen rel p q := Quotient.exact he
  have hc := (Sixth.respects hr) 1
  exact h (by simpa only [mul_one] using hc)

private theorem Sixth.quot_mul (a b c i j k : ℕ) :
    toQ (mono a b c) * toQ (mono i j k) = toQ (mono (a + i) (b + j) (c + k)) := by
  change toQ (mono a b c * mono i j k) = _
  rw [Sixth.mono_mul]

private theorem Sixth.quot_pow (a b c n : ℕ) :
    toQ (mono a b c) ^ n = toQ (mono (n * a) (n * b) (n * c)) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.zero_mul]
    change toQ 1 = toQ (mono 0 0 0)
    congr 1
    apply WithZero.coe_inj.mpr
    change (0 : Fin 3 → ℕ) = ![0, 0, 0]
    funext i
    fin_cases i <;> rfl
  | succ n ih => rw [pow_succ, ih, Sixth.quot_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]

private theorem Sixth.terminal (a b c : ℕ) (h : a + b + c = 6) :
    toQ (mono a b c) =
      if 0 < a ∧ 0 < b ∧ 0 < c then toQ 0
      else if 0 < a ∧ c = 0 then toQ (mono 6 0 0)
      else if 0 < b ∧ a = 0 then toQ (mono 0 6 0)
      else toQ (mono 0 0 6) := by
  have eq_of_rel {p q} (hp : rel p q) : toQ p = toQ q := Quotient.sound (ConGen.Rel.of p q hp)
  split_ifs with hm hx hy
  · exact eq_of_rel (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a, b, c, hm.1, hm.2.1, hm.2.2, h, rfl, rfl⟩))))
  · obtain ⟨ha, rfl⟩ := hx
    exact eq_of_rel (Or.inl ⟨a, b, ha, by omega, rfl, rfl⟩)
  · obtain ⟨hb, rfl⟩ := hy
    exact eq_of_rel (Or.inr (Or.inl ⟨b, c, hb, by omega, rfl, rfl⟩))
  · have hb : b = 0 := by omega
    subst b
    exact eq_of_rel (Or.inr (Or.inr (Or.inl ⟨a, c, by omega, by omega, rfl, rfl⟩)))

private theorem Sixth.term (r s t : ℂ) (a b c : ℕ) :
    (single (toQ (mono 1 0 0)) r : MonoidAlgebra ℂ Q) ^ a *
      single (toQ (mono 0 1 0)) s ^ b * single (toQ (mono 0 0 1)) t ^ c =
      single (toQ (mono a b c)) (r ^ a * s ^ b * t ^ c) := by
  simp only [single_pow, Sixth.quot_pow, Sixth.quot_mul, single_mul_single,
    Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero]

private theorem Sixth.scale (n : ℕ) (q : Q) (x : ℂ) :
    n • (single q x : MonoidAlgebra ℂ Q) = single q (n • x) := by
  exact ((singleAddHom q).map_nsmul n x).symm

private theorem Sixth.expand {R : Type*} [CommSemiring R] (x y z : R) :
    (x + y + z) ^ 6 =
      (6 • (x ^ 1 * y ^ 5 * z ^ 0) +
        15 • (x ^ 2 * y ^ 4 * z ^ 0) +
        20 • (x ^ 3 * y ^ 3 * z ^ 0) +
        15 • (x ^ 4 * y ^ 2 * z ^ 0) +
        6 • (x ^ 5 * y ^ 1 * z ^ 0) +
        x ^ 6 * y ^ 0 * z ^ 0) +
      (6 • (x ^ 0 * y ^ 1 * z ^ 5) +
        15 • (x ^ 0 * y ^ 2 * z ^ 4) +
        20 • (x ^ 0 * y ^ 3 * z ^ 3) +
        15 • (x ^ 0 * y ^ 4 * z ^ 2) +
        6 • (x ^ 0 * y ^ 5 * z ^ 1) +
        x ^ 0 * y ^ 6 * z ^ 0) +
      (x ^ 0 * y ^ 0 * z ^ 6 +
        6 • (x ^ 1 * y ^ 0 * z ^ 5) +
        15 • (x ^ 2 * y ^ 0 * z ^ 4) +
        20 • (x ^ 3 * y ^ 0 * z ^ 3) +
        15 • (x ^ 4 * y ^ 0 * z ^ 2) +
        6 • (x ^ 5 * y ^ 0 * z ^ 1)) +
      (30 • (x ^ 1 * y ^ 1 * z ^ 4) +
        60 • (x ^ 1 * y ^ 2 * z ^ 3) +
        60 • (x ^ 1 * y ^ 3 * z ^ 2) +
        30 • (x ^ 1 * y ^ 4 * z ^ 1) +
        60 • (x ^ 2 * y ^ 1 * z ^ 3) +
        90 • (x ^ 2 * y ^ 2 * z ^ 2) +
        60 • (x ^ 2 * y ^ 3 * z ^ 1) +
        60 • (x ^ 3 * y ^ 1 * z ^ 2) +
        60 • (x ^ 3 * y ^ 2 * z ^ 1) +
        30 • (x ^ 4 * y ^ 1 * z ^ 1)) := by
  simp only [nsmul_eq_mul]
  ring

private theorem Sixth.binomial_form (r s t : ℂ) :
    ∃ mixed : ℂ,
      (single (toQ (mono 1 0 0)) r + single (toQ (mono 0 1 0)) s +
        single (toQ (mono 0 0 1)) t : MonoidAlgebra ℂ Q) ^ 6 =
        single (toQ (mono 6 0 0)) ((r + s) ^ 6 - s ^ 6) +
        single (toQ (mono 0 6 0)) ((s + t) ^ 6 - t ^ 6) +
        single (toQ (mono 0 0 6)) ((t + r) ^ 6 - r ^ 6) + single (toQ 0) mixed := by
  rw [Sixth.expand]
  simp only [Sixth.term, Sixth.scale]
  simp (config := {singlePass := true}) (disch := decide) only [Sixth.terminal]
  norm_num only [and_true, and_false, true_and, false_and, ite_true, ite_false]
  simp only [← single_add]
  rw [show 6 • (r ^ 1 * s ^ 5 * t ^ 0) +
        15 • (r ^ 2 * s ^ 4 * t ^ 0) +
        20 • (r ^ 3 * s ^ 3 * t ^ 0) +
        15 • (r ^ 4 * s ^ 2 * t ^ 0) +
        6 • (r ^ 5 * s ^ 1 * t ^ 0) +
        r ^ 6 * s ^ 0 * t ^ 0 = (r + s) ^ 6 - s ^ 6 by
    simp only [nsmul_eq_mul]
    ring]
  rw [show 6 • (r ^ 0 * s ^ 1 * t ^ 5) +
        15 • (r ^ 0 * s ^ 2 * t ^ 4) +
        20 • (r ^ 0 * s ^ 3 * t ^ 3) +
        15 • (r ^ 0 * s ^ 4 * t ^ 2) +
        6 • (r ^ 0 * s ^ 5 * t ^ 1) +
        r ^ 0 * s ^ 6 * t ^ 0 = (s + t) ^ 6 - t ^ 6 by
    simp only [nsmul_eq_mul]
    ring]
  rw [show r ^ 0 * s ^ 0 * t ^ 6 +
        6 • (r ^ 1 * s ^ 0 * t ^ 5) +
        15 • (r ^ 2 * s ^ 0 * t ^ 4) +
        20 • (r ^ 3 * s ^ 0 * t ^ 3) +
        15 • (r ^ 4 * s ^ 0 * t ^ 2) +
        6 • (r ^ 5 * s ^ 0 * t ^ 1) = (t + r) ^ 6 - r ^ 6 by
    simp only [nsmul_eq_mul]
    ring]
  exact ⟨_, rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  dsimp only [wishpool_target_prop]
  refine ⟨?_, ?_⟩
  · norm_num only [Sixth.quot_pow]
    exact ⟨Sixth.separates (by decide), Sixth.separates (by decide), Sixth.separates (by decide),
      Sixth.separates (by decide), Sixth.separates (by decide), Sixth.separates (by decide)⟩
  · intro w hw
    refine ⟨?_, ?_⟩
    · have hx : toQ (mono 1 0 0) ≠ toQ 0 := Sixth.separates (by decide)
      have hxy : toQ (mono 1 0 0) ≠ toQ (mono 0 1 0) := Sixth.separates (by decide)
      have hxz : toQ (mono 1 0 0) ≠ toQ (mono 0 0 1) := Sixth.separates (by decide)
      exact ⟨_, hx, by simp [coeff_add, hxy.symm, hxz.symm]⟩
    · intro q hq
      obtain ⟨mixed, hm⟩ := Sixth.binomial_form 1 w (w ^ 2)
      have hsum := hw.geom_sum_eq_zero (by decide : 1 < 3)
      norm_num [Finset.sum_range_succ] at hsum
      have h₁ : 1 + w = -(w ^ 2) := by linear_combination hsum
      have h₂ : w + w ^ 2 = -1 := by linear_combination hsum
      have h₃ : w ^ 2 + 1 = -w := by linear_combination hsum
      have hpow : w ^ 6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, hw.pow_eq_one, one_pow]
      have hpow₂ : (w ^ 2) ^ 6 = 1 := by rw [pow_right_comm, hpow, one_pow]
      rw [h₁, h₂, h₃, Even.neg_pow (by decide : Even 6), Even.neg_pow (by decide : Even 6),
        Even.neg_pow (by decide : Even 6), hpow, hpow₂, one_pow, sub_self] at hm
      simp [hm, Ne.symm hq]
