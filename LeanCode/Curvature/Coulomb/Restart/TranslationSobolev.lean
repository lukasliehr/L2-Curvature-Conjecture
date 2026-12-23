import Curvature.Coulomb.Restart.TranslationSmooth

/-!
# Smooth dependence on the translation in the Sobolev spaces

For Lemma `st:fd043-1:window-implicit`. The derivative of `z ↦ τ_z f` in `L²` is given by the weak
derivatives of `f ∈ H¹`. Hence `z ↦ τ_z` is of class `Cʳ` as an operator from `H^{r+2}` to `H¹`,
and `(t,z) ↦ τ_z f_t` is smooth on `[a,b] × ℝ³` for a smooth path `f` in all `Hʳ`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Shift

open Harmonic (X)
open Elliptic (H1 Form L2Field WeakGradient)
open Sobolev (HasWeakDeriv HasWeakPartial L2Class axis)
open Connection (Buffer.Path)
open Connection.Buffer (Cb H join shift advance zero)
open Weighted (JetIndex degree)
open Mixed (unitIndex)
open Window (graphEquiv graphEquiv_value testH testH_ae testH_dense slotL sum_slotL evaluationD
  evaluationD_apply evaluation_contDiff BoundedPath SobolevPath firstIndex first_directions)

section Class

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The components of a one-form of class `L²`. -/
def slot (i : Fin 3) : L2Field (Form W) →L[ℝ] L2Field W :=
  (PiLp.proj 2 (fun _ : Fin 3 => W) i : Form W →L[ℝ] W).compLpL 2 volume

theorem slot_ae (i : Fin 3) (G : L2Field (Form W)) : ⇑(slot i G) =ᵐ[volume] fun x => G x i :=
  (PiLp.proj 2 (fun _ : Fin 3 => W) i : Form W →L[ℝ] W).coeFn_compLp G

theorem slope_ae (g : Fin 3 → L2Field W) (h : X) :
    ⇑(slope g h) =ᵐ[volume] fun x => ∑ i, h i • g i x := by
  rw [slope_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_smul (h i) (g i)] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

/-- The one-form with given components. -/
def ofSlots (g : Fin 3 → L2Field W) : L2Field (Form W) := ∑ i, (slotL W i).compLpL 2 volume (g i)

theorem ofSlots_ae (g : Fin 3 → L2Field W) :
    ⇑(ofSlots g) =ᵐ[volume] fun x => WithLp.toLp 2 fun i => g i x := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : Fin 3) := (slotL W i).coeFn_compLp (g i)
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [Finset.sum_apply, ← sum_slotL]
  exact Finset.sum_congr rfl fun i _ => hx i

end Class

section Derivative

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem test_hasFDerivAt {φ : X → W} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (z : X) :
    HasFDerivAt (fun z => shiftL z (testH hφ hs).value)
      (slope fun i => shiftL z (slot i (testH hφ hs).gradient)) z := by
  refine derivative_shifted (E := L2Field W) (fun z => (shiftL z).toContinuousLinearMap)
    shiftL_shiftL ?_ z
  refine .of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  have hK : IsCompact (Metric.cthickening 1 (tsupport φ)) := hs.isCompact.cthickening
  let χ : L2Field ℝ := indicatorConstLp 2 hK.measurableSet hK.measure_ne_top (1:ℝ)
  have hD : UniformContinuous (fderiv ℝ φ) :=
    (hs.fderiv ℝ).uniformContinuous_of_continuous (hφ.continuous_fderiv (by simp))
  obtain ⟨δ, hδ, hb⟩ := taylor_uniform (fun x => (hφ.differentiable (by simp) x).hasFDerivAt) hD
    (ε := c / (‖χ‖ + 1)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds 0 hδ, Metric.ball_mem_nhds 0 zero_lt_one] with h hh h1
  rw [sub_zero]
  have hχ : ‖shiftL h (testH hφ hs).value - shiftL 0 (testH hφ hs).value -
      slope (fun i => slot i (testH hφ hs).gradient) h‖ ≤ c / (‖χ‖ + 1) * ‖h‖ * ‖χ‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    have ha := testH_ae hφ hs
    filter_upwards [Lp.coeFn_sub (shiftL h (testH hφ hs).value - shiftL 0 (testH hφ hs).value)
      (slope (fun i => slot i (testH hφ hs).gradient) h),
      Lp.coeFn_sub (shiftL h (testH hφ hs).value) (shiftL 0 (testH hφ hs).value),
      shiftL_of ha.1 h, shiftL_of ha.1 0, slope_ae (fun i => slot i (testH hφ hs).gradient) h,
      ae_all_iff.mpr fun i => slot_ae i (testH hφ hs).gradient, ha.2,
      indicatorConstLp_coeFn (p := 2) (hs := hK.measurableSet) (hμs := hK.measure_ne_top)
        (c := (1:ℝ))] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    have he : ∑ i, h i • slot i (testH hφ hs).gradient x = fderiv ℝ φ x h := by
      conv_rhs => rw [slope_axis (fderiv ℝ φ x), slope_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h₆ i, h₇]
      rfl
    rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₄, h₅, he, add_zero, h₈]
    by_cases hx : x ∈ Metric.cthickening 1 (tsupport φ)
    · rw [indicator_of_mem hx, norm_one, mul_one]
      exact hb h (mem_ball_zero_iff.mp hh) x
    · have hx₀ : x ∉ tsupport φ := fun hm => hx (Metric.self_subset_cthickening _ hm)
      have hx₁ : x + h ∉ tsupport φ := fun hm => hx
        (Metric.mem_cthickening_of_dist_le x (x + h) 1 _ hm (by
          rw [dist_self_add_right]
          exact (mem_ball_zero_iff.mp h1).le))
      rw [image_eq_zero_of_notMem_tsupport hx₀, image_eq_zero_of_notMem_tsupport hx₁,
        image_eq_zero_of_notMem_tsupport fun hm => hx₀ (tsupport_fderiv_subset ℝ hm),
        _root_.zero_apply, sub_zero, sub_zero, norm_zero]
      positivity
  refine hχ.trans ?_
  have hn : 0 < ‖χ‖ + 1 := by positivity
  calc c / (‖χ‖ + 1) * ‖h‖ * ‖χ‖ = c * ‖h‖ * (‖χ‖ / (‖χ‖ + 1)) := by ring
    _ ≤ c * ‖h‖ * 1 := by
      gcongr
      exact (div_le_one hn).mpr (by linarith)
    _ = c * ‖h‖ := mul_one _

/-- The derivative of the translation of a function of class `H¹` in `L²`. -/
theorem shiftL_hasFDerivAt (u : H1 ℝ W) (z : X) :
    HasFDerivAt (fun z => shiftL z u.value) (slope fun i => shiftL z (slot i u.gradient)) z := by
  obtain ⟨φ, hφ, hc, ht⟩ := testH_dense u
  have hn (n : ℕ) : ‖testH (hφ n) (hc n) - u‖ = ‖(testH (hφ n) (hc n)).value - u.value‖ +
      ‖(testH (hφ n) (hc n)).gradient - u.gradient‖ := H1.norm_eq _
  have h₀ := tendsto_iff_norm_sub_tendsto_zero.mp ht
  have hv : Tendsto (fun n => (testH (hφ n) (hc n)).value) atTop (𝓝 u.value) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _)
      (fun n => (le_add_of_nonneg_right (norm_nonneg _)).trans_eq (hn n).symm) h₀)
  have hg : Tendsto (fun n => (testH (hφ n) (hc n)).gradient) atTop (𝓝 u.gradient) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _)
      (fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans_eq (hn n).symm) h₀)
  refine hasFDerivAt_of_tendstoUniformly (l := atTop)
    (f := fun n z => shiftL z (testH (hφ n) (hc n)).value)
    (f' := fun n z => slope fun i => shiftL z (slot i (testH (hφ n) (hc n)).gradient))
    (g' := fun z => slope fun i => shiftL z (slot i u.gradient)) ?_
    (fun n z => test_hasFDerivAt (hφ n) (hc n) z)
    (fun z => ((shiftL z).continuous.tendsto _).comp hv) z
  have hs : Tendsto (fun n => ∑ i : Fin 3, ‖slot i (u.gradient - (testH (hφ n) (hc n)).gradient)‖)
      atTop (𝓝 0) := by
    have hi (i : Fin 3) : Tendsto (fun n => ‖slot i (u.gradient -
        (testH (hφ n) (hc n)).gradient)‖) atTop (𝓝 0) := by
      have h := (((slot (W := W) i).continuous.norm.tendsto (u.gradient - u.gradient)).comp
        (tendsto_const_nhds.sub hg))
      rwa [sub_self, map_zero, norm_zero] at h
    simpa using tendsto_finsetSum Finset.univ fun i _ => hi i
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hs.eventually_lt_const hε] with n hn z
  rw [dist_eq_norm, slope_sub]
  refine (slope_norm _).trans_lt (lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ => ?_) hn)
  rw [← map_sub, ← map_sub, (shiftL z).norm_map]

/-- The derivative of the translation in `L²` in terms of the weak derivatives. -/
theorem weak_hasFDerivAt {f : L2Field W} {g : Fin 3 → L2Field W}
    (h : ∀ i, HasWeakDeriv volume ⊤ [axis i] f (g i)) (z : X) :
    HasFDerivAt (fun z => shiftL z f) (slope fun i => shiftL z (g i)) z := by
  have hw : WeakGradient ⊤ f (ofSlots g) := by
    refine ⟨(h 0).source, fun i => (h i).congr .rfl (ae_restrict_of_ae ?_)⟩
    filter_upwards [ofSlots_ae g] with x hx
    rw [hx]
  have ha := H1.ofWeak_ae ℝ (Lp.memLp f) (Lp.memLp (ofSlots g)) hw
  have hu : (H1.ofWeak ℝ (Lp.memLp f) (Lp.memLp (ofSlots g)) hw).value = f := Lp.ext ha.1
  have hi (i : Fin 3) :
      slot i (H1.ofWeak ℝ (Lp.memLp f) (Lp.memLp (ofSlots g)) hw).gradient = g i := by
    refine Lp.ext ((slot_ae i _).trans ?_)
    filter_upwards [ha.2, ofSlots_ae g] with x h₁ h₂
    rw [h₁, h₂]
  have hd := shiftL_hasFDerivAt (H1.ofWeak ℝ (Lp.memLp f) (Lp.memLp (ofSlots g)) hw) z
  rw [hu, show (fun i => shiftL z (slot i (H1.ofWeak ℝ (Lp.memLp f) (Lp.memLp (ofSlots g))
    hw).gradient)) = fun i => shiftL z (g i) from funext fun i => congrArg _ (hi i)] at hd
  exact hd

end Derivative

section Jets

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem readH_congr {r : ℕ} (u : H r W) {α β : JetIndex r} (h : α.val = β.val) :
    H.read α u = H.read β u := by rw [Subtype.ext h]

/-- The translation from `H^{1+r}` to `H¹`. -/
def orbitH (r : ℕ) (z : X) : H (1 + r) W →L[ℝ] H 1 W :=
  (shiftJ 1 z).comp (H.derivative (β := 0) (degree_zero_add r))

theorem read_orbitH (r : ℕ) (z : X) (u : H (1 + r) W) (α : JetIndex 1) :
    H.read α (orbitH r z u) = shiftL z (H.read (shift (degree_zero_add r) α) u) := rfl

theorem value_orbitH (r : ℕ) (z : X) (u : H (1 + r) W) :
    H.value 1 (orbitH r z u) = shiftL z (H.value (1 + r) u) :=
  congrArg (shiftL z) (readH_congr u (zero_add _))

theorem orbitH_norm (r : ℕ) (z : X) : ‖(orbitH r z : H (1 + r) W →L[ℝ] H 1 W)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, H.norm_eq (orbitH r z u), H.norm_eq u]
  have h (α : JetIndex 1) : ‖H.read α (orbitH r z u)‖ =
      ‖H.read (shift (degree_zero_add r) α) u‖ := by
    rw [read_orbitH]
    exact (shiftL z).norm_map _
  refine (Finset.sum_congr rfl fun α _ => h α).trans_le ?_
  refine (Finset.sum_map Finset.univ (shift (degree_zero_add r))
    fun β => ‖H.read β u‖).symm.trans_le ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _

/-- The partial derivatives in the scale `H^{1+r}`. -/
def stepH (r : ℕ) (i : Fin 3) : H (1 + (r + 1)) W →L[ℝ] H (1 + r) W :=
  H.derivative (β := unitIndex i) (degree_unit_add i (by omega))

theorem read_weak {r : ℕ} (u : H (1 + (r + 1)) W) (α : JetIndex 1) (i : Fin 3) :
    HasWeakDeriv volume ⊤ [axis i] (H.read (shift (degree_zero_add (r + 1)) α) u)
      (H.read (shift (degree_zero_add r) α) (stepH r i u)) := by
  have hα : degree α.val + 1 ≤ 1 + (r + 1) := by
    have := Weighted.mem_indices.mp α.property
    omega
  have h := H.selected hα u (firstIndex i)
  have h₃ : H.read (shift hα (firstIndex i)) u =
      H.read (shift (degree_zero_add r) α) (stepH r i u) := by
    refine readH_congr u ?_
    change α.val + unitIndex i = unitIndex i + (0 + α.val)
    rw [zero_add, add_comm]
  rw [HasWeakPartial, show (firstIndex i).val = Pi.single i 1 from rfl, first_directions,
    readH_congr u (α := shift hα (zero 1)) (β := shift (degree_zero_add (r + 1)) α)
      (add_comm _ _), h₃] at h
  exact h

theorem orbitH_component (r : ℕ) (z : X) (u : H (1 + (r + 1)) W) (α : JetIndex 1) :
    HasFDerivAt (fun y => H.read α (orbitH (r + 1) y u))
      (slope fun i => H.read α (orbitH r z (stepH r i u))) z :=
  ((weak_hasFDerivAt (f := H.read (shift (degree_zero_add (r + 1)) α) u)
    (g := fun i => H.read (shift (degree_zero_add r) α) (stepH r i u))
      (read_weak u α) z).congr_of_eventuallyEq
        (.of_forall fun y => read_orbitH (r + 1) y u α)).congr_fderiv
          (congrArg slope (funext fun i => (read_orbitH r z (stepH r i u) α).symm))

theorem orbitH_hasFDerivAt (r : ℕ) (z : X) (u : H (1 + (r + 1)) W) :
    HasFDerivAt (fun y => orbitH (r + 1) y u)
      ((evaluationD (F := fun r => H (1 + r) W) orbitH stepH r z).flip u) z := by
  rw [evaluationD_flip (S := fun r => H (1 + r) W) orbitH stepH r z u]
  exact tuple_slope (E := L2Class 3 W) (H 1 W) fun α => orbitH_component r z u α

/-- The translation on `H^{1+(r+1)}` with values in `H¹` is of class `Cʳ`. -/
theorem orbitH_smooth (r : ℕ) : ContDiff ℝ r fun z =>
    (orbitH (r + 1) z : H (1 + (r + 1)) W →L[ℝ] H 1 W) :=
  evaluation_contDiff (F := fun r => H (1 + r) W) orbitH_norm orbitH_hasFDerivAt r

end Jets

section Path

variable {a b : ℝ}

theorem path_contDiffOn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ∞}
    {y : ℝ → Y} (h : Buffer.Path a b k y) : ContDiffOn ℝ k y (Icc a b) := by
  by_cases hab : a = b
  · subst hab
    rw [Icc_self]
    intro t ht
    rw [mem_singleton_iff.mp ht]
    exact contDiffWithinAt_singleton
  · rwa [Buffer.Path, if_neg hab] at h

/-- The translations of a smooth path in all `C_b^r` depend smoothly on time and translation. -/
theorem bounded_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → X → E}
    (hf : ∀ r, BoundedPath a b ⊤ r f) {q : ℝ → Cb 1 E}
    (hq : ∀ t ∈ Icc a b, Cb.field (q t) = f t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × X => shiftC 1 p.2 (q p.1)) (Icc a b ×ˢ univ) := by
  refine contDiffOn_infty.mpr fun k => ?_
  obtain ⟨F, hF, he⟩ := hf (1 + 2 * (k + 1))
  have hF' : ContDiffOn ℝ k (fun p : ℝ × X => F p.1) (Icc a b ×ˢ univ) :=
    ((path_contDiffOn hF).of_le (mod_cast le_top)).comp contDiffOn_fst fun p hp => hp.1
  have hd : ContDiffOn ℝ k (fun p : ℝ × X =>
      (orbitC (k + 1) p.2 : Cb (1 + 2 * (k + 1)) E →L[ℝ] Cb 1 E)) (Icc a b ×ˢ univ) :=
    ((orbitC_smooth (E := E) k).comp contDiff_snd).contDiffOn
  refine (hd.clm_apply hF').congr fun p hp => Cb.ext ?_
  rw [field_shiftC, field_orbitC, hq p.1 hp.1, he p.1 hp.1]

/-- The translations of a smooth path in all `Hʳ` depend smoothly on time and translation. -/
theorem sobolev_orbit {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {f : ℝ → X → W} (hf : ∀ r, SobolevPath a b ⊤ r f) {G : ℝ → H1 ℝ W}
    (hG : ∀ t ∈ Icc a b, (G t).value =ᵐ[volume] f t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × X => shiftH p.2 (G p.1)) (Icc a b ×ˢ univ) := by
  refine contDiffOn_infty.mpr fun k => ?_
  obtain ⟨F, hF, he⟩ := hf (1 + (k + 1))
  have hF' : ContDiffOn ℝ k (fun p : ℝ × X => F p.1) (Icc a b ×ˢ univ) :=
    ((path_contDiffOn hF).of_le (mod_cast le_top)).comp contDiffOn_fst fun p hp => hp.1
  have hd : ContDiffOn ℝ k (fun p : ℝ × X =>
      (orbitH (k + 1) p.2 : H (1 + (k + 1)) W →L[ℝ] H 1 W)) (Icc a b ×ˢ univ) :=
    ((orbitH_smooth (W := W) k).comp contDiff_snd).contDiffOn
  refine ((graphEquiv W).contDiff.comp_contDiffOn (hd.clm_apply hF')).congr fun p hp => ?_
  refine H1.ext ((shiftH_value p.2 (G p.1)).trans ?_)
  refine Eq.trans ?_ (graphEquiv_value (orbitH (k + 1) p.2 (F p.1))).symm
  rw [value_orbitH]
  exact congrArg (shiftL p.2) (Lp.ext ((hG p.1 hp.1).trans (he p.1 hp.1).symm))

end Path
end Curvature.Coulomb.Shift
