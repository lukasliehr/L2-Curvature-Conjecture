import Curvature.TransportCap.Scalars
import Curvature.TransportCap.Symbols

/-!
# Weights and scalar increments

The bounds of Lemma `st:fd139-1:weights`. The increments of the weights follow from the increment
of the null lapse along the shortest arc, the ones of `Lχ₀` from the chord bound of the normals,
and the ones of `τ` from the full spatial slots by `|tr F| ≤ √3 |F|`. The constant depends on `K`,
`K_sh` and the finite set of powers only.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere σ identifyPlane planeAt)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Dispersive (angularD angularD_apply)

/-- The increment of a function on the sphere from a bound of its round differential. -/
theorem sphere_increment {f : Sphere → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 1 f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ θ, ‖angularD f θ‖ ≤ C) (θ ϑ : Sphere) : |f θ - f ϑ| ≤ 2 * C * ‖θ.val - ϑ.val‖ := by
  have he (w : Sphere) : Initial.RoundCaps.differential f w = angularD f w := by
    refine ContinuousLinearMap.ext fun e => ?_
    obtain ⟨u,rfl⟩ := (identifyPlane w).surjective e
    rw [Initial.RoundCaps.differential_eq hf,angularD_apply]
  have h1 := Initial.RoundCaps.increment hf (K := C) (fun w => (he w).symm ▸ h w) ϑ θ
  have h2 := Initial.RoundCaps.dist_le ϑ θ
  rw [Subtype.dist_eq,dist_eq_norm] at h2
  have h3 : π / 2 ≤ 2 := by linarith [Real.pi_le_four]
  calc |f θ - f ϑ| ≤ C * Angular.roundAngle ϑ θ := h1
    _ ≤ C * (2 * ‖θ.val - ϑ.val‖) := mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) hC
    _ = _ := by ring

/-- Two values and an increment of the weights, uniformly in the degree. -/
theorem Weights.increments (V : Finset ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ v ∈ V, ∀ (r : ℕ) (x y : ℝ),
    |x - 1| ≤ (1 / 64 : ℝ) / 2 → |y - 1| ≤ (1 / 64 : ℝ) / 2 →
      |lapse v r x| ≤ C * (1 / 64) ^ r ∧ |volume v r x| ≤ C * (1 / 64) ^ r ∧
      |lapse v r x - lapse v r y| ≤ C * (1 / 64) ^ r * |x - y| ∧
        |volume v r x - volume v r y| ≤ C * (1 / 64) ^ r * |x - y| := by
  obtain ⟨C,hC,h⟩ := Weights.bounds V
  refine ⟨C,hC,fun v hv r x y hx hy => ?_⟩
  let s : Set ℝ := Metric.closedBall 1 ((1 / 64 : ℝ) / 2)
  have hs {x : ℝ} (hx : |x - 1| ≤ (1 / 64 : ℝ) / 2) : x ∈ s := by
    rwa [Metric.mem_closedBall,Real.dist_eq]
  have hs' {x : ℝ} (hx : x ∈ s) : |x - 1| ≤ (1 / 64 : ℝ) / 2 := by
    rwa [Metric.mem_closedBall,Real.dist_eq] at hx
  have main {f : ℝ → ℝ} (hf : ∀ x ∈ s, ∃ P, HasDerivAt f P x ∧ |P| ≤ C * (1 / 64) ^ r) :
      |f x - f y| ≤ C * (1 / 64) ^ r * |x - y| := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f' := deriv f) (s := s)
      (fun z hz => ?_) (fun z hz => ?_) (convex_closedBall _ _) (hs hy) (hs hx)
    · obtain ⟨P,h1,-⟩ := hf z hz
      exact (h1.deriv.symm ▸ h1).hasDerivWithinAt
    · obtain ⟨P,h1,h2⟩ := hf z hz
      rwa [h1.deriv]
  obtain ⟨-,-,-,-,h1,-,h2,-⟩ := h v hv r x hx
  refine ⟨h1,h2,main fun z hz => ?_,main fun z hz => ?_⟩
  · obtain ⟨P,-,hP,-,-,hb,-⟩ := h v hv r z (hs' hz)
    exact ⟨P,hP,hb⟩
  · obtain ⟨-,Q,-,hQ,-,-,-,hb⟩ := h v hv r z (hs' hz)
    exact ⟨Q,hQ,hb⟩

namespace Transport

variable {S K Ksh : ℝ} {G : Transport S K} (m : Localizer Ksh) {p : ℝ × Space}

theorem norm_le (hp : p.1 ∈ Icc 0 S) (V : Space) : ‖V‖ ≤ √K * G.slab.length p V := by
  have hK : 0 < K := zero_lt_one.trans_le G.one_le
  have h1 := (G.compared p hp V).1
  have h2 : ‖V‖ ^ 2 ≤ K * G.slab.slice p V V := by
    have h := mul_le_mul_of_nonneg_left h1 hK.le
    rwa [← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul] at h
  calc ‖V‖ = √(‖V‖ ^ 2) := (Real.sqrt_sq (norm_nonneg V)).symm
    _ ≤ √(K * G.slab.slice p V V) := Real.sqrt_le_sqrt h2
    _ = _ := Real.sqrt_mul hK.le _

/-- The derivative of the cutoff along the generator is bounded. -/
theorem cutSlope_le (hp : p.1 ∈ Icc 0 S) (θ : Sphere) : |G.cutSlope m p θ| ≤ Ksh * √K := by
  have h1 : G.slab.length p (G.N p θ) = 1 := by
    have h := Optical.PhaseSlab.normal_unit G.phase hp (mem_univ θ)
    exact (congrArg Real.sqrt h).trans Real.sqrt_one
  have h2 := norm_le (G := G) hp (G.N p θ)
  rw [h1,mul_one] at h2
  rw [cutSlope_eq m hp θ,← Real.norm_eq_abs]
  exact ((fderiv ℝ m.χ₀ p.2).le_opNorm _).trans
    (mul_le_mul (m.slope _) h2 (norm_nonneg _) (zero_le_one.trans m.one_le))

theorem cutSlope_increment (hp : p.1 ∈ Icc 0 S) (θ ϑ : Sphere) :
    |G.cutSlope m p θ - G.cutSlope m p ϑ| ≤
      Ksh * (√K * G.slab.length p (G.N p θ - G.N p ϑ)) := by
  rw [cutSlope_eq m hp θ,cutSlope_eq m hp ϑ,← map_sub,← Real.norm_eq_abs]
  exact ((fderiv ℝ m.χ₀ p.2).le_opNorm _).trans
    (mul_le_mul (m.slope _) (norm_le hp _) (norm_nonneg _) (zero_le_one.trans m.one_le))

theorem lapse_contMDiff (hp : p.1 ∈ Icc 0 S) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 1 (G.b p) := fun θ =>
  (lapse_smooth G.phase hp (mem_univ θ)).of_le (by simp)

end Transport

namespace Cap

variable {S K Ksh : ℝ} {G : Transport S K} {c : Cap G} {ε : ℝ}

/-- The increment of the null lapse. -/
theorem FirstOrder.lapse (h : c.FirstOrder ε) (hε : 0 ≤ ε) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
    (θ ϑ : Sphere) : |G.b p θ - G.b p ϑ| ≤ 2 * (K * ε) * ‖θ.val - ϑ.val‖ :=
  sphere_increment (Transport.lapse_contMDiff hp)
    (mul_nonneg (zero_le_one.trans G.one_le) hε) (h.slope p hp) θ ϑ

theorem size_nonneg {p : ℝ × Space} (T : Tensor.ComplexTensor Space 0 2) : 0 ≤ G.size p T :=
  length_nonneg T

/-- The bounds of the null expansion from the full spatial slots. -/
theorem tau_size {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ ϑ : Sphere) :
    |G.tau p θ| ≤ 2 * |G.size p (G.chi p θ)| ∧
      |G.tau p θ - G.tau p ϑ| ≤ 2 * |G.size p (G.chi p θ - G.chi p ϑ)| := by
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [abs_of_nonneg (size_nonneg _),abs_of_nonneg (size_nonneg _)]
  exact ⟨(tau_length G.phase hp (mem_univ θ)).trans
      (mul_le_mul_of_nonneg_right h3 (size_nonneg _)),
    (tau_increment G.phase hp (mem_univ θ) (mem_univ ϑ)).trans
      (mul_le_mul_of_nonneg_right h3 (size_nonneg _))⟩

/-- The norms of the null expansion in the lemma, with the constants `4K` and `2K`. -/
theorem FirstOrder.tau (h : c.FirstOrder ε) (hε : 0 ≤ ε) :
    c.Q (fun p => G.tau p c.ν) + c.own 2 G.tau ≤ ENNReal.ofReal (4 * K * ε) ∧
      c.own 2 (fun p θ => G.tau p θ - G.tau p c.ν) ≤ ENNReal.ofReal (2 * K * ε * c.δ) := by
  have hK : 0 ≤ K := zero_le_one.trans G.one_le
  have h1 : c.Q (fun p => G.tau p c.ν) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (K * ε) :=
    (c.Q_scale fun p hp => (tau_size hp c.ν c.ν).1).trans
      (mul_le_mul_right (le_self_add.trans h.centre) _)
  have h2 : c.own 2 G.tau ≤ ENNReal.ofReal 2 * ENNReal.ofReal (K * ε) :=
    (c.own_scale (F' := fun p θ => G.size p (G.chi p θ)) fun p hp θ _ =>
      (tau_size hp θ c.ν).1).trans (mul_le_mul_right h.own_chi _)
  have h3 : c.own 2 (fun p θ => G.tau p θ - G.tau p c.ν) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (K * ε * c.δ) :=
    (c.own_scale (F' := fun p θ => G.size p (G.chi p θ - G.chi p c.ν)) fun p hp θ _ =>
      (tau_size hp θ c.ν).2).trans (mul_le_mul_right (le_self_add.trans h.increment) _)
  rw [← ENNReal.ofReal_mul zero_le_two] at h1 h2 h3
  refine ⟨(add_le_add h1 h2).trans_eq ?_,h3.trans_eq ?_⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · congr 1
    ring

/-- The bounds of Lemma `st:fd139-1:weights`. The constant is chosen before the slab, the cap, the
cutoff, the size, the degree and the point. -/
theorem weight_bounds (K Ksh : ℝ) (V : Finset ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : ℝ} (G : Transport S K) (c : Cap G) (m : Localizer Ksh), c.FirstOrder m.ε →
    (∀ v ∈ V, ∀ (r : ℕ), ∀ ϵ ∈ ({0,1} : Set ℝ), ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
      (|G.weightP v r p θ| ≤ C * (1 / 64) ^ r ∧ |G.weightP v r p θ - G.weightP v r p c.ν| ≤
        C * (1 / 64) ^ r * (m.ε * c.δ)) ∧
      (|G.weightM ϵ v r p θ| ≤ C * (1 / 64) ^ r ∧ |G.weightM ϵ v r p θ - G.weightM ϵ v r p c.ν| ≤
        C * (1 / 64) ^ r * (m.ε * c.δ))) ∧
    (∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |G.cutSlope m p θ| ≤ C ∧
      |G.cutSlope m p θ - G.cutSlope m p c.ν| ≤ C * c.δ ∧ |G.tau p θ| ≤ C * m.ε) ∧
    (c.Q (fun p => G.tau p c.ν) + c.own 2 G.tau ≤ ENNReal.ofReal (C * m.ε) ∧
      c.own 2 (fun p θ => G.tau p θ - G.tau p c.ν) ≤ ENNReal.ofReal (C * m.ε * c.δ)) ∧
    (c.Q (fun p => G.d p c.ν) + c.own 2 G.d ≤ ENNReal.ofReal (C * m.ε) ∧
      c.own 2 (fun p θ => G.d p θ - G.d p c.ν) ≤ ENNReal.ofReal (C * m.ε * c.δ)) := by
  rcases lt_or_ge K 1 with hK | hK
  · exact ⟨1,le_rfl,fun G => absurd G.one_le (not_le.mpr hK)⟩
  rcases lt_or_ge Ksh 1 with hs | hs
  · exact ⟨1,le_rfl,fun _ _ m => absurd m.one_le (not_le.mpr hs)⟩
  obtain ⟨B,hB,hw⟩ := Weights.increments V
  let A : ℝ := B * (1 + ∑ v ∈ V, |v|)
  have hV : 0 ≤ ∑ v ∈ V, |v| := Finset.sum_nonneg fun v _ => abs_nonneg v
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hs0 : 0 < Ksh := zero_lt_one.trans_le hs
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hA : B ≤ A := le_mul_of_one_le_right hB0.le (le_add_of_nonneg_right hV)
  have hA0 : 0 < A := hB0.trans_le hA
  have hr : √K ≤ K := (Real.sqrt_le_left hK0.le).mpr (by nlinarith)
  refine ⟨A * (2 * K) + Ksh * K ^ 2 + 4 * K,?_,fun {S} G c m h => ?_⟩
  · nlinarith [mul_pos hA0 hK0,mul_pos hs0 (pow_pos hK0 2)]
  have hε := m.pos
  have hδ := c.δ_pos
  have hκ (r : ℕ) : (0:ℝ) < (1 / 64) ^ r := by positivity
  have c1 : A * (2 * K) ≤ A * (2 * K) + Ksh * K ^ 2 + 4 * K := by
    nlinarith [mul_pos hs0 (pow_pos hK0 2)]
  have c0 : A ≤ A * (2 * K) := le_mul_of_one_le_right hA0.le (by linarith)
  have c2 : Ksh * K ^ 2 ≤ A * (2 * K) + Ksh * K ^ 2 + 4 * K := by nlinarith [mul_pos hA0 hK0]
  have c3 : 4 * K ≤ A * (2 * K) + Ksh * K ^ 2 + 4 * K := by
    nlinarith [mul_pos hs0 (pow_pos hK0 2),mul_pos hA0 hK0]
  set C : ℝ := A * (2 * K) + Ksh * K ^ 2 + 4 * K
  have hC0 : 0 < C := (mul_pos four_pos hK0).trans_le c3
  -- values and increments of a weight from the bounds as a function of the lapse
  have weight {f : ℝ → ℝ} {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) {θ : Sphere} (hθ : θ ∈ c.cap)
      {r : ℕ} (h1 : |f (G.b p θ)| ≤ A * (1 / 64) ^ r)
      (h2 : |f (G.b p θ) - f (G.b p c.ν)| ≤ A * (1 / 64) ^ r * |G.b p θ - G.b p c.ν|) :
      |f (G.b p θ)| ≤ C * (1 / 64) ^ r ∧
        |f (G.b p θ) - f (G.b p c.ν)| ≤ C * (1 / 64) ^ r * (m.ε * c.δ) := by
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right (c0.trans c1) (hκ r).le),h2.trans ?_⟩
    have h3 : |G.b p θ - G.b p c.ν| ≤ 2 * (K * m.ε) * c.δ :=
      (h.lapse hε.le hp θ c.ν).trans (mul_le_mul_of_nonneg_left (c.mem_cap.mp hθ) (by positivity))
    calc A * (1 / 64) ^ r * |G.b p θ - G.b p c.ν| ≤ A * (1 / 64) ^ r * (2 * (K * m.ε) * c.δ) :=
          mul_le_mul_of_nonneg_left h3 (mul_pos hA0 (hκ r)).le
      _ = A * (2 * K) * (1 / 64) ^ r * (m.ε * c.δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1 (hκ r).le)
          (mul_pos hε hδ).le
  refine ⟨fun v hv r ϵ hϵ p hp θ hθ => ?_,fun p hp θ hθ => ⟨?_,?_,?_⟩,?_,?_⟩
  · obtain ⟨w1,w2,w3,w4⟩ := hw v hv r (G.b p θ) (G.b p c.ν) (h.near p hp θ) (h.near p hp c.ν)
    have hv' : |ϵ * v| ≤ ∑ v ∈ V, |v| := by
      have h1 : |ϵ| ≤ 1 := by
        rcases hϵ with rfl | rfl <;> norm_num
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg v) h1).trans
        (Finset.single_le_sum (f := fun v => |v|) (fun v _ => abs_nonneg v) hv)
    have hsum {x y : ℝ} {b : ℝ} (hx : |x| ≤ B * b) (hy : |y| ≤ B * b) :
        |x + ϵ * v * y| ≤ A * b := by
      have hb : 0 ≤ B * b := (abs_nonneg _).trans hx
      calc |x + ϵ * v * y| ≤ |x| + |ϵ * v| * |y| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ B * b + (∑ v ∈ V, |v|) * (B * b) :=
            add_le_add hx (mul_le_mul hv' hy (abs_nonneg _) hV)
        _ = _ := by simp only [A]; ring
    constructor
    · exact weight (f := Weights.lapse v r) hp hθ
        (w1.trans (mul_le_mul_of_nonneg_right hA (hκ r).le))
        (w3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (hκ r).le)
          (abs_nonneg _)))
    · rw [Transport.weightM_eq hp,Transport.weightM_eq hp]
      refine weight (f := fun b => Weights.volume v r b + ϵ * v * Weights.lapse v r b) hp hθ
        (hsum w2 w1) ?_
      have h1 := hsum (b := (1 / 64) ^ r * |G.b p θ - G.b p c.ν|) (w4.trans_eq (by ring))
        (w3.trans_eq (by ring))
      refine (le_of_eq (congrArg _ ?_)).trans (h1.trans_eq (by ring))
      ring
  · refine (Transport.cutSlope_le m hp θ).trans (le_trans ?_ c2)
    exact mul_le_mul_of_nonneg_left (hr.trans (by nlinarith)) hs0.le
  · refine (Transport.cutSlope_increment m hp θ c.ν).trans ?_
    have h1 := (c.chord p hp θ hθ).trans (mul_le_mul_of_nonneg_left (c.mem_cap.mp hθ) hK0.le)
    calc Ksh * (√K * G.slab.length p (G.N p θ - G.N p c.ν)) ≤ Ksh * (K * (K * c.δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hr h1 (Real.sqrt_nonneg _) hK0.le) hs0.le
      _ = Ksh * K ^ 2 * c.δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c2 hδ.le
  · refine (h.trace p hp θ hθ).trans (mul_le_mul_of_nonneg_right (le_trans ?_ c3) hε.le)
    linarith
  · obtain ⟨h1,h2⟩ := h.tau hε.le
    refine ⟨h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right c3 hε.le)),
      h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans (by linarith) c3) hε.le)
      hδ.le
  · refine ⟨(add_le_add (le_add_self.trans h.centre) h.own_d).trans ?_,
      (le_add_self.trans h.increment).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (le_trans (b := 4 * K) (a := 2 * K) (by linarith) c3) hε.le))
      ring
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_trans (by linarith) c3) hε.le) hδ.le

end Cap

end Curvature.TransportCap
