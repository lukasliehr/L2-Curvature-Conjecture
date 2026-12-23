import Curvature.Coulomb.Data.Rotation
import Curvature.Coulomb.Window.Products
import Curvature.Geometry.BorelNorm
import Curvature.Geometry.Temporal.Orientation.Regularity

/-!
# Bounds for the differentiated rotational transport

Lemma `st:fd042-1:transport-bounds`. The identity `Γ̇ = n(F + W)`, the pointwise bounds for the two
sources and `|dn| = n|a|` reduce the estimate to products of at most three factors. Hölder with the
exponents `(3,6)` and `(∞,2)` and the buffer bounds give the constants.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

local notation "I" => 𝓘(ℝ, X)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

section Norms

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {f g : M → ℝ}

theorem product_three_six (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 2 μ ≤ eLpNorm f 3 μ * eLpNorm g 6 μ := by
  letI : ENNReal.HolderTriple 3 6 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have h := eLpNorm_le_mul_of_ae_le_mul (p := 3) (q := 6) (r := 2) (h := fun x => f x * g x) hf hg
    zero_le_one (.of_forall fun x => by rw [norm_mul,one_mul])
  rwa [ENNReal.ofReal_one,one_mul] at h

theorem product_top_two (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 2 μ ≤ eLpNorm f ⊤ μ * eLpNorm g 2 μ := by
  have h := eLpNorm_le_mul_of_ae_le_mul (p := ⊤) (q := 2) (r := 2) (h := fun x => f x * g x) hf hg
    zero_le_one (.of_forall fun x => by rw [norm_mul,one_mul])
  rwa [ENNReal.ofReal_one,one_mul] at h

theorem eLpNorm_scale {c : ℝ} (hc : 0 ≤ c) {a : ℝ≥0∞} (h : eLpNorm f 2 μ ≤ a) :
    eLpNorm (fun x => c * f x) 2 μ ≤ ENNReal.ofReal c * a := by
  have he := eLpNorm_const_smul (μ := μ) (p := 2) c f
  rw [Real.enorm_of_nonneg hc] at he
  exact he.trans_le (mul_le_mul_right h _)

theorem eLpNorm_sum {a b : ℝ≥0∞} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (ha : eLpNorm f 2 μ ≤ a) (hb : eLpNorm g 2 μ ≤ b) :
    eLpNorm (fun x => f x + g x) 2 μ ≤ a + b :=
  (eLpNorm_add_le hf hg (by norm_num)).trans (add_le_add ha hb)

end Norms

namespace Leaf

variable {J : Time.Domain} (P : SlabMetric J) (r : J)

/-- The observer length of `Dʲ𝐑` is continuous on a leaf. -/
theorem curvatureLength_continuous (j : ℕ) : Continuous (curvatureLength P r j) := by
  letI : IsManifold A 1 (J × X) := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hs := (slice_smooth r).continuous
  exact P.lorentzian.continuous_observerNorm_regular hs (fun x => T_unit P (slice r x))
    (fun a => (P.temporal.normal_continuous a).comp hs.continuousOn fun _ h => h)
    (P.lorentzian.toSmoothMetric.regular_jetTensor transitions (finBasis ℝ Event) j)

/-- `|dn| = n|a|` on a leaf. -/
theorem lapse_length (x : X) : length (riemannian P r) (differential fun y => P.n (r.val,y)) x =
    P.n (r.val,x) * vectorLength (metric P r) (acceleration P r) x := by
  have h : differential (fun y => P.n (r.val,y)) x =
      P.n (r.val,x) • lower (metric P r) (acceleration P r) x := by
    refine MultilinearMap.ext fun w => ?_
    rw [differential_apply,mvfderiv,mfderiv_eq_fderiv]
    exact lapse_space P r x (w 0)
  have he : length (riemannian P r) (differential fun y => P.n (r.val,y)) x = length
      (riemannian P r) (fun y => P.n (r.val,y) • lower (metric P r) (acceleration P r) y) x := by
    simp only [length,Sequence.Bundle.length,h]
  rw [he,length_smul,length_lower,abs_of_pos (P.n_pos (slab_mem P r x))]

theorem acceleration_field : SmoothOn (acceleration P r) univ :=
  (contMDiffOn_vectorSpace_iff_contDiffOn (V := acceleration P r)).mpr
    (acceleration_smooth P r).contDiffOn

end Leaf

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    {g : BilinearField I X} (hg : IsRiemannian I g) {U W : Field X V i}

theorem Smooth.add (hU : Smooth U) (hW : Smooth W) : Smooth (U + W) :=
  smooth_of_entries fun K => (hU.entry (tupleAxis K)).add (hW.entry (tupleAxis K))

theorem cov_add (hU : Smooth U) (hW : Smooth W) : cov hg.toSmoothMetric (U + W) =
    cov hg.toSmoothMetric U + cov hg.toSmoothMetric W := by
  funext x
  refine MultilinearMap.ext fun v => ?_
  obtain ⟨u,w,rfl⟩ : ∃ (u : X) (w : Fin i → X), v = Fin.cons u w :=
    ⟨v 0,Fin.tail v,(Fin.cons_self_tail v).symm⟩
  have hd : fderiv ℝ (fun y => (U + W) y w) x u =
      fderiv ℝ (fun y => U y w) x u + fderiv ℝ (fun y => W y w) x u :=
    DFunLike.congr_fun (fderiv_add ((hU.entry w).differentiable (by simp) x)
      ((hW.entry w).differentiable (by simp) x)) u
  refine (cov_cartesian hg (hU.add hW) x u w).trans ((congrArg₂ (· - ·) hd
    (Finset.sum_add_distrib (f := fun j => U x (update w j _))
      (g := fun j => W x (update w j _)))).trans ?_)
  refine (add_sub_add_comm _ _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact (cov_cartesian hg hU x u w).symm
  · exact (cov_cartesian hg hW x u w).symm

end Calculus

namespace BufferData

variable {s b c l C_S H t : ℝ} {B : BufferData s b c l C_S H} {E : Fin 3 → Event → X}

/-- The pointwise bounds for `Γ̇` and `∇Γ̇`, with the lengths of the data. -/
theorem IsFrame.rotation_lengths (h : IsFrame B E)
    (hE : ∀ i, Leaf.Fermi B.space (Leaf.lift (E i))) (ht : t ∈ Icc s b) (x : X) :
    let r := B.time ht
    let hg := Leaf.riemannian B.space r
    let D := dot B.J.carrier (Leaf.rotation B.space E) t
    let R (j : ℕ) := Leaf.curvatureLength B.space r j x
    let a := vectorLength (Leaf.metric B.space r) (Leaf.acceleration B.space r) x
    let a' := derivativeLength hg (Leaf.acceleration B.space r) x
    let κ := length hg (Leaf.k B.space r) x
    let κ' := length hg (cov hg.toSmoothMetric (Leaf.k B.space r)) x
    let γ := length hg (Leaf.rotation B.space E t) x
    length hg D x ≤ R 0 + 2 * a * κ ∧
    length hg (cov hg.toSmoothMetric D) x ≤ a * (R 0 + 2 * a * κ) +
      (R 1 + (3 * κ + 2 * γ) * R 0) + (2 * a' * κ + 2 * a * κ' + 4 * a * κ * γ) := by
  intro r hg D R a a' κ κ' γ
  have hF := h.leaf r
  have ha := Leaf.acceleration_field B.space r
  have hn : ContDiff ℝ ∞ fun y : X => B.space.n (t,y) := B.space.smooth_n.spatial r.property
  have hn₀ : 0 < B.space.n (t,x) := B.space.n_pos (Leaf.slab_mem B.space r x)
  have hn₁ : B.space.n (t,x) ≤ 1 := (B.lapse t ht x).2
  let F := Leaf.curvatureSource B.space r fun i y => E i (t,y)
  let W := accelerationSource (Leaf.metric B.space r) (fun i y => E i (t,y))
    (Leaf.acceleration B.space r) (Leaf.k B.space r)
  have hF' : Smooth F := Leaf.curvatureSource_smooth B.space r hF
  have hW' : Smooth W := accelerationSource_smooth hg hF ha (Leaf.k_smooth B.space r)
  have hD : D = fun y => B.space.n (t,y) • (F + W) y := funext fun y => h.rotation_dot hE r y
  have hγ : γ = length hg (rotational hg.toSmoothMetric fun i y => E i (t,y)) x :=
    congrArg (fun U => length hg U x) (Leaf.rotation_eq B.space r E)
  obtain ⟨f₀,f₁⟩ := Leaf.curvature_source B.space r hF x
  obtain ⟨w₀,w₁⟩ := acceleration_source hg hF ha (Leaf.k_smooth B.space r) x
  have f₂ : length hg (cov hg.toSmoothMetric F) x ≤ R 1 + (3 * κ + 2 * γ) * R 0 :=
    f₁.trans_eq (congrArg (fun z => R 1 + (3 * κ + 2 * z) * R 0) hγ.symm)
  have w₂ : length hg (cov hg.toSmoothMetric W) x ≤ 2 * a' * κ + 2 * a * κ' + 4 * a * κ * γ :=
    w₁.trans_eq (congrArg (fun z => 2 * a' * κ + 2 * a * κ' + 4 * a * κ * z) hγ.symm)
  have hs : length hg (F + W) x ≤ R 0 + 2 * a * κ :=
    (length_add_le hg F W x).trans (add_le_add f₀ w₀)
  have hs₀ := length_nonneg hg (F + W) x
  have hc : length hg (cov hg.toSmoothMetric (F + W)) x ≤ (R 1 + (3 * κ + 2 * γ) * R 0) +
      (2 * a' * κ + 2 * a * κ' + 4 * a * κ * γ) := by
    rw [cov_add hg hF' hW']
    exact (length_add_le hg _ _ x).trans (add_le_add f₂ w₂)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hl : length hg (differential fun y => B.space.n (t,y)) x = B.space.n (t,x) * a :=
    Leaf.lapse_length B.space r x
  rw [hD]
  constructor
  · rw [length_smul,abs_of_pos hn₀]
    exact (mul_le_of_le_one_left hs₀ hn₁).trans hs
  · rw [(hF'.add hW').cov_smul hg.toSmoothMetric hn.contMDiff]
    refine (length_add_le hg _ _ x).trans ?_
    rw [length_smul,length_dTensor,abs_of_pos hn₀,hl]
    have h₁ := (mul_le_of_le_one_left (length_nonneg hg
      (cov hg.toSmoothMetric (F + W)) x) hn₁).trans hc
    have h₂ : B.space.n (t,x) * a * length hg (F + W) x ≤ a * (R 0 + 2 * a * κ) :=
      mul_le_mul (mul_le_of_le_one_left ha₀ hn₁) hs hs₀ ha₀
    linarith

/-- **Lemma** `st:fd042-1:transport-bounds`. For a smooth adapted frame which satisfies the Fermi
equation, with `N = ‖Γ‖₂ + ‖∇Γ‖₂` and `‖Γ‖₆ ≤ C_S‖∇Γ‖₂` on a leaf. The value `N = ∞` is allowed. -/
theorem IsFrame.transport_bounds (h : IsFrame B E)
    (hE : ∀ i, Leaf.Fermi B.space (Leaf.lift (E i))) (ht : t ∈ Icc s b)
    (h₆ : B.leafNorm ht 6 (Leaf.rotation B.space E t) ≤ ENNReal.ofReal C_S *
      B.leafNorm ht 2 (Leaf.covariant B.space (Leaf.rotation B.space E) t)) :
    B.leafNorm ht 2 (dot (Icc s b) (Leaf.rotation B.space E) t) ≤ ENNReal.ofReal (H + 2 * H^2) ∧
    B.leafNorm ht 2 (cov (Leaf.riemannian B.space (B.time ht)).toSmoothMetric
        (dot (Icc s b) (Leaf.rotation B.space E) t)) ≤
      ENNReal.ofReal (H + 8 * H^2 + 2 * H^3) + ENNReal.ofReal (2 * H * C_S + 4 * H^2) *
        (B.leafNorm ht 2 (Leaf.rotation B.space E t) +
          B.leafNorm ht 2 (Leaf.covariant B.space (Leaf.rotation B.space E) t)) := by
  rw [← B.full h.lt]
  let r := B.time ht
  let hg := Leaf.riemannian B.space r
  let μ := volumeMeasure hg
  let D := dot B.J.carrier (Leaf.rotation B.space E) t
  let R (j : ℕ) := Leaf.curvatureLength B.space r j
  let a := vectorLength (Leaf.metric B.space r) (Leaf.acceleration B.space r)
  let a' := derivativeLength hg (Leaf.acceleration B.space r)
  let κ := length hg (Leaf.k B.space r)
  let κ' := length hg (cov hg.toSmoothMetric (Leaf.k B.space r))
  let γ := length hg (Leaf.rotation B.space E t)
  let q := ENNReal.ofReal H
  let N₀ := eLpNorm γ 2 μ
  let N₁ := B.leafNorm ht 2 (Leaf.covariant B.space (Leaf.rotation B.space E) t)
  have ha := Leaf.acceleration_field B.space r
  have hl := lower_smooth hg ha
  have hk := Leaf.k_smooth B.space r
  have cR (j : ℕ) : Continuous (R j) := Leaf.curvatureLength_continuous B.space r j
  have ca : Continuous a :=
    (hl.length_continuous hg).congr fun x => length_lower hg _ x
  have ca' : Continuous a' :=
    ((hl.derivative hg.toSmoothMetric).length_continuous hg).congr fun x => length_cov_lower hg ha x
  have cκ : Continuous κ := hk.length_continuous hg
  have cκ' : Continuous κ' := (hk.derivative hg.toSmoothMetric).length_continuous hg
  have cγ : Continuous γ :=
    ((Leaf.rotation_smooth B.space h.slab).slice r.property).length_continuous hg
  have m {f : X → ℝ} (hf : Continuous f) : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  obtain ⟨⟨r₂,r₃,-,r₂'⟩,⟨k₀,k₂,k₆,k₂'⟩,a₀,a₃,-⟩ := Leaf.le_bounds B.space r
  have hb := B.bound t ht
  have r₂ : eLpNorm (R 0) 2 μ ≤ q := r₂.trans hb
  have r₃ : eLpNorm (R 0) 3 μ ≤ q := r₃.trans hb
  have r₂' : eLpNorm (R 1) 2 μ ≤ q := r₂'.trans hb
  have k₀ : eLpNorm κ ⊤ μ ≤ q := k₀.trans hb
  have k₂ : eLpNorm κ 2 μ ≤ q := k₂.trans hb
  have k₆ : eLpNorm κ 6 μ ≤ q := k₆.trans hb
  have k₂' : eLpNorm κ' 2 μ ≤ q := k₂'.trans hb
  have a₀ : eLpNorm a ⊤ μ ≤ q := a₀.trans hb
  have a₃ : eLpNorm a' 3 μ ≤ q := a₃.trans hb
  have hH := B.H_nonneg
  have hC : 0 ≤ C_S := zero_le_one.trans B.one_le_S
  have t₁ : eLpNorm (fun x => a x * R 0 x) 2 μ ≤ q * q :=
    (product_top_two (m ca) (m (cR 0))).trans (mul_le_mul' a₀ r₂)
  have t₂ : eLpNorm (fun x => a x * κ x) 2 μ ≤ q * q :=
    (product_top_two (m ca) (m cκ)).trans (mul_le_mul' a₀ k₂)
  have t₃ : eLpNorm (fun x => a x * (a x * κ x)) 2 μ ≤ q * (q * q) :=
    (product_top_two (m ca) (m (ca.mul cκ))).trans (mul_le_mul' a₀ t₂)
  have t₄ : eLpNorm (fun x => R 0 x * κ x) 2 μ ≤ q * q :=
    (product_three_six (m (cR 0)) (m cκ)).trans (mul_le_mul' r₃ k₆)
  have t₅ : eLpNorm (fun x => R 0 x * γ x) 2 μ ≤ q * (ENNReal.ofReal C_S * N₁) :=
    (product_three_six (m (cR 0)) (m cγ)).trans (mul_le_mul' r₃ h₆)
  have t₆ : eLpNorm (fun x => a' x * κ x) 2 μ ≤ q * q :=
    (product_three_six (m ca') (m cκ)).trans (mul_le_mul' a₃ k₆)
  have t₇ : eLpNorm (fun x => a x * κ' x) 2 μ ≤ q * q :=
    (product_top_two (m ca) (m cκ')).trans (mul_le_mul' a₀ k₂')
  have t₈ : eLpNorm (fun x => a x * (κ x * γ x)) 2 μ ≤ q * (q * N₀) :=
    (product_top_two (m ca) (m (cκ.mul cγ))).trans (mul_le_mul' a₀
      ((product_top_two (m cκ) (m cγ)).trans (mul_le_mul' k₀ le_rfl)))
  have hp (x : X) := h.rotation_lengths hE ht x
  have two : (0:ℝ) ≤ 2 := by norm_num
  constructor
  · have h₁ : eLpNorm (length hg D) 2 μ ≤ eLpNorm (fun x => R 0 x + 2 * (a x * κ x)) 2 μ :=
      eLpNorm_mono_real fun x => by
        rw [Real.norm_of_nonneg (length_nonneg hg _ x),← mul_assoc]
        exact (hp x).1
    refine (h₁.trans (eLpNorm_sum (m (cR 0)) (m (by fun_prop)) r₂
      (eLpNorm_scale two t₂))).trans_eq ?_
    rw [ENNReal.ofReal_add hH (by positivity),ENNReal.ofReal_mul two,sq,ENNReal.ofReal_mul hH]
  · let f : X → ℝ := fun x => R 1 x + (a x * R 0 x + (2 * (a x * (a x * κ x)) +
      (3 * (R 0 x * κ x) + (2 * (a' x * κ x) + (2 * (a x * κ' x) +
        (2 * (R 0 x * γ x) + 4 * (a x * (κ x * γ x))))))))
    have h₁ : eLpNorm (length hg (cov hg.toSmoothMetric D)) 2 μ ≤ eLpNorm f 2 μ :=
      eLpNorm_mono_real fun x => by
        rw [Real.norm_of_nonneg (length_nonneg hg _ x)]
        refine (hp x).2.trans_eq ?_
        change _ = R 1 x + _
        ring
    have h₂ : eLpNorm f 2 μ ≤ q + (q * q + (ENNReal.ofReal 2 * (q * (q * q)) +
        (ENNReal.ofReal 3 * (q * q) + (ENNReal.ofReal 2 * (q * q) + (ENNReal.ofReal 2 * (q * q) +
          (ENNReal.ofReal 2 * (q * (ENNReal.ofReal C_S * N₁)) +
            ENNReal.ofReal 4 * (q * (q * N₀)))))))) := by
      refine eLpNorm_sum (m (cR 1)) (m (by fun_prop)) r₂' ?_
      refine eLpNorm_sum (m (by fun_prop)) (m (by fun_prop)) t₁ ?_
      refine eLpNorm_sum (m (by fun_prop)) (m (by fun_prop)) (eLpNorm_scale two t₃) ?_
      refine eLpNorm_sum (m (by fun_prop)) (m (by fun_prop)) (eLpNorm_scale (by norm_num) t₄) ?_
      refine eLpNorm_sum (m (by fun_prop)) (m (by fun_prop)) (eLpNorm_scale two t₆) ?_
      refine eLpNorm_sum (m (by fun_prop)) (m (by fun_prop)) (eLpNorm_scale two t₇) ?_
      exact eLpNorm_sum (m (by fun_prop)) (m (by fun_prop)) (eLpNorm_scale two t₅)
        (eLpNorm_scale (by norm_num) t₈)
    refine (h₁.trans h₂).trans ?_
    have e₁ : ENNReal.ofReal (H + 8 * H^2 + 2 * H^3) = q + 8 * (q * q) + 2 * (q * (q * q)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add hH (by positivity),
        ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow hH,
        ENNReal.ofReal_pow hH,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
      ring
    have e₂ : ENNReal.ofReal (2 * H * C_S + 4 * H^2) =
        2 * (q * ENNReal.ofReal C_S) + 4 * (q * q) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),mul_assoc,
        ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul hH,ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow hH,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
      ring
    rw [e₁,e₂,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    calc _ = q + 8 * (q * q) + 2 * (q * (q * q)) +
          (2 * (q * ENNReal.ofReal C_S) * N₁ + 4 * (q * q) * N₀) := by ring
      _ ≤ _ := by
        refine add_le_add_right ?_ _
        rw [add_mul]
        exact add_le_add (mul_le_mul_right le_add_self _) (mul_le_mul_right le_self_add _)

end BufferData
end Curvature.Coulomb
