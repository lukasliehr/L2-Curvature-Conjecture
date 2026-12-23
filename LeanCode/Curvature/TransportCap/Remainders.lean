import Curvature.TransportCap.Slopes
import Curvature.TransportCap.TensorProducts

/-!
# The square of the shear and the excess test

The scalar algebra in Theorem `st:a17-transport-cap:decomposition`. For lengths `x, y ≥ 0` one has
`x² = yR + E` with `R = (2x-y)_+` and `E = min{x²,(x-y)²}`. The excess `(h² - Cεh)_+` of the
increment of `χ` is bounded by the square of the increment of `Y`, so the split implies the scalar
test of part (i).
-/

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere)
open Optical.AngularGeometry Optical.PhaseSlab

/-- The factor `R = (2x-y)_+`. -/
def remainder (x y : ℝ) : ℝ := max (2 * x - y) 0

/-- The square `E = min{x²,(x-y)²}`. -/
def defect (x y : ℝ) : ℝ := min (x ^ 2) ((x - y) ^ 2)

/-- The excess `(h² - Cεh)_+`. -/
def excess (C ε h : ℝ) : ℝ := max (h ^ 2 - C * ε * h) 0

theorem square_split {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 2 = y * remainder x y + defect x y ∧
    0 ≤ remainder x y ∧ remainder x y ≤ 2 * x ∧ |remainder x y - y| ≤ 2 * |x - y| ∧
      0 ≤ defect x y ∧ defect x y ≤ (x - y) ^ 2 := by
  rcases le_total y (2 * x) with h | h
  · have h1 : (x - y) ^ 2 ≤ x ^ 2 := by nlinarith
    rw [remainder,max_eq_left (by linarith),defect,min_eq_right h1]
    refine ⟨by ring,by linarith,by linarith,?_,sq_nonneg _,le_rfl⟩
    rw [show 2 * x - y - y = 2 * (x - y) by ring,abs_mul,abs_two]
  · have h1 : x ^ 2 ≤ (x - y) ^ 2 := by nlinarith
    rw [remainder,max_eq_right (by linarith),defect,min_eq_left h1]
    refine ⟨by ring,le_rfl,by linarith,?_,sq_nonneg _,h1⟩
    rw [zero_sub,abs_neg,abs_of_nonneg hy,abs_sub_comm,abs_of_nonneg (by linarith)]
    linarith

/-- At the centre `R = y` and `E = 0`. -/
theorem remainder_self {y : ℝ} (hy : 0 ≤ y) : remainder y y = y ∧ defect y y = 0 := by
  constructor
  · rw [remainder,max_eq_left (by linarith)]
    ring
  · rw [defect,sub_self,zero_pow two_ne_zero,min_eq_right (sq_nonneg y)]

theorem excess_nonneg (C ε h : ℝ) : 0 ≤ excess C ε h := le_max_right _ _

theorem square_le_excess (C ε h : ℝ) : h ^ 2 ≤ C * ε * h + excess C ε h :=
  sub_le_iff_le_add'.mp (le_max_left _ _)

/-- If `h ≤ e + d` and `2e ≤ Cε`, the excess is at most `d²`. -/
theorem excess_le {C ε h d e : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e) (h1 : h ≤ e + d)
    (h2 : 2 * e ≤ C * ε) : excess C ε h ≤ d ^ 2 := by
  refine max_le ?_ (sq_nonneg d)
  have h3 := mul_le_mul_of_nonneg_right h2 hh
  rcases le_total e h with h4 | h4
  · nlinarith [mul_self_le_mul_self (sub_nonneg.mpr h4) (sub_le_iff_le_add'.mpr h1)]
  · nlinarith [mul_le_mul_of_nonneg_right h4 hh]

theorem excess_measurable (C ε : ℝ) : Measurable (excess C ε) := by
  unfold excess
  fun_prop

theorem remainder_measurable : Measurable fun z : ℝ × ℝ => remainder z.1 z.2 := by
  unfold remainder
  fun_prop

theorem defect_measurable : Measurable fun z : ℝ × ℝ => defect z.1 z.2 := by
  unfold defect
  fun_prop

namespace Cap

variable {S K Ksh : ℝ} {G : Transport S K} (c : Cap G) {ε : ℝ}
    {X Y : ℝ × Space → Sphere → Tensor Space 0 2}

/-- The length of the increment `H = χ_ω - χ_ν` in the full spatial slots. -/
def jump (p : ℝ × Space) (θ : Sphere) : ℝ := G.size p (G.chi p θ - G.chi p c.ν)

/-- The scalar test of part (i), a bound for the excess at each angle of the cap. -/
def Test (ε C : ℝ) : Prop := ∀ θ ∈ c.cap,
  eLpNorm (fun p => excess C ε (c.jump p θ)) 2 G.V ≤ ENNReal.ofReal (C * ε ^ 2 * c.δ ^ 2)

variable {c}

/-- The form `χ` is the part `Y` of the split up to a tensor of length at most `(K_sh+K)ε`. -/
theorem Split.parts (h : c.Split ε Ksh X Y) (hF : c.FirstOrder ε) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ c.cap) : ∃ T : Tensor.ComplexTensor Space 0 2,
      G.chi p θ = (Y p θ,0) + T ∧ G.size p T ≤ (Ksh + K) * ε := by
  refine ⟨(X p θ,0) + (G.tau p θ / 2) • screenSlots G.phase p θ,?_,?_⟩
  · have h1 : (X p θ + Y p θ,(0 : Tensor Space 0 2)) = (X p θ,0) + (Y p θ,0) :=
      Prod.ext rfl (add_zero _).symm
    refine (chiSlots_split G.phase p θ).trans ?_
    rw [show hatSlots G.phase p θ = _ from h.sum p hp θ hθ,h1]
    change _ + (G.tau p θ / 2) • _ = _
    abel
  · have h1 : tensorLength G.slab p (screenSlots G.phase p θ) = √2 :=
      screenSlots_length G.phase hp (mem_univ θ)
    have h2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h3 : tensorLength G.slab p ((G.tau p θ / 2) • screenSlots G.phase p θ) ≤ K * ε := by
      rw [length_smul,abs_div,abs_two]
      calc |G.tau p θ| / 2 * tensorLength G.slab p (screenSlots G.phase p θ) ≤
            |G.tau p θ| / 2 * 2 := mul_le_mul_of_nonneg_left (h1.trans_le h2) (by positivity)
        _ ≤ _ := by linarith [hF.trace p hp θ hθ]
    exact (length_add_le _ _).trans ((add_le_add (h.small p hp θ hθ) h3).trans_eq (by ring))

/-- The increment of `χ` and the one of `Y` differ by at most `2(K_sh+K)ε`. -/
theorem Split.jump_le (h : c.Split ε Ksh X Y) (hF : c.FirstOrder ε) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ c.cap) :
    c.jump p θ ≤ 2 * (Ksh + K) * ε + G.size p (Y p θ - Y p c.ν,0) := by
  obtain ⟨T,h1,h2⟩ := h.parts hF hp hθ
  obtain ⟨T',h3,h4⟩ := h.parts hF hp c.center_mem
  have hd : (Y p θ - Y p c.ν,(0 : Tensor Space 0 2)) = (Y p θ,0) - (Y p c.ν,0) :=
    Prod.ext rfl (sub_zero _).symm
  have he : G.chi p θ - G.chi p c.ν = (Y p θ - Y p c.ν,0) + (T - T') := by
    rw [h1,h3,hd]
    abel
  calc c.jump p θ ≤ G.size p (Y p θ - Y p c.ν,0) + (G.size p T + G.size p T') := by
        rw [jump,he]
        exact (length_add_le _ _).trans (add_le_add_right (length_sub_le _ _) _)
    _ ≤ _ := by linarith

/-- The length of `χ` is the one of `Y` up to `(K_sh+K)ε`. -/
theorem Split.size_le (h : c.Split ε Ksh X Y) (hF : c.FirstOrder ε) {p : ℝ × Space}
    (hp : p.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ c.cap) :
    G.size p (G.chi p θ) ≤ G.size p (Y p θ,0) + (Ksh + K) * ε := by
  obtain ⟨T,h1,h2⟩ := h.parts hF hp hθ
  rw [h1]
  exact (length_add_le _ _).trans (add_le_add_right h2 _)

/-- The split implies the scalar test, with a constant which depends on `K` and `K_sh` only. -/
theorem Split.test (h : c.Split ε Ksh X Y) (hF : c.FirstOrder ε) (hε : 0 ≤ ε) (hs : 1 ≤ Ksh) :
    c.Test ε (max (4 * (Ksh + K)) (Ksh ^ 2)) := by
  intro θ hθ
  have hK := G.one_le
  let D (p : ℝ × Space) : ℝ := G.size p (Y p θ - Y p c.ν,0)
  have hD (p : ℝ × Space) : 0 ≤ D p := length_nonneg _
  have h1 : eLpNorm (fun p => excess (max (4 * (Ksh + K)) (Ksh ^ 2)) ε (c.jump p θ)) 2 G.V ≤
      eLpNorm (fun p => ‖D p‖ ^ (2:ℝ)) 2 G.V := by
    refine eLpNorm_mono_ae (G.ae_slab.mono fun p hp => ?_)
    rw [Real.norm_of_nonneg (excess_nonneg _ _ _),Real.norm_of_nonneg (hD p),Real.rpow_two,
      Real.norm_of_nonneg (sq_nonneg _)]
    refine excess_le (length_nonneg _) (e := 2 * (Ksh + K) * ε) (by positivity)
      (h.jump_le hF hp hθ) ?_
    calc 2 * (2 * (Ksh + K) * ε) = 4 * (Ksh + K) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hε
  refine h1.trans ?_
  have h2 := h.increment θ hθ 4 (.inl rfl)
  have h3 : (2:ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  have hδ := c.δ_pos.le
  rw [eLpNorm_norm_rpow _ zero_lt_two,h3]
  refine (ENNReal.rpow_le_rpow h2 zero_le_two).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,Real.rpow_two]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (Ksh * ε * c.δ) ^ 2 = Ksh ^ 2 * (ε ^ 2 * c.δ ^ 2) := by ring
    _ ≤ max (4 * (Ksh + K)) (Ksh ^ 2) * (ε ^ 2 * c.δ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = _ := by ring

end Cap

end Curvature.TransportCap
