import Curvature.Atoms.Radial
import Curvature.Atoms.Slicing
import Curvature.ProductSlab.Atoms.Weak
import Curvature.ProductSlab.RadialCap.Phases
import Curvature.ProductSlab.RadialCap.Pullback

/-!
# Signed derivative operators on a cylinder

The first part of Lemma `st:fd161-2:radial-cap`. On a normal line the level `u_{σ,ω}(t,x)` is a
monotone function of the time with `|∂_tu| = n|du|`, so the substitution of the level bounds the
integral of `|du| p(ω,u)` over the cylinder and the sphere by a multiple of `∫p dωdv`. With the
bound of `|du|` on the cylinder this gives the operators `P_{Y,j,σ}` and `M_{Y,j,σ}`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Real Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms.Radial (W Output transform product norm_transform)
open Impulse (cube cube_compact)
open Wave (Point)
open Wave.Normal

namespace Product

variable {S : ℝ} (P : Product S)

/-- The hypotheses on the phases for a slab of positive length: the slice differentials do not
vanish, and `e₀u_{σ,ω} = -σ|du_{σ,ω}|`. -/
structure Eikonal : Prop where
  pos : 0 < S
  slope_pos : ∀ ε θ {p}, p ∈ strip 0 S → 0 < ‖P.grad (P.u ε θ) p‖
  signed : ∀ ε θ {p}, p ∈ strip 0 S → P.normal (P.u ε θ) p = -ε.val * ‖P.grad (P.u ε θ) p‖

variable {P} in
theorem Regular.eikonal {Λ : ℝ} (h : P.Regular Λ) (hS : 0 < S) : P.Eikonal :=
  ⟨hS,h.slope_pos,h.signed hS⟩

/-- The volume `dℳ` of a cylinder times the round area. -/
abbrev capVolume (L : ℝ) : Measure (Point 3 × Sphere) :=
  (P.volumeOn (Impulse.cylinder S L)).prod Angular.σ

instance (L : ℝ) : IsFiniteMeasure (P.volumeOn (Impulse.cylinder S L)) :=
  P.finite_volume (Impulse.cylinder_compact S L) (cylinder_strip L)

/-- The point `(ω,u_{σ,ω}(y))` of the sphere times the line. -/
def level (ε : Sign) (z : Point 3 × Sphere) : Sphere × ℝ := (z.2,P.u ε z.2 z.1)

/-- The weight `i(e_ju_{σ,ω})(y)`. -/
def weight (j : Fin 4) (ε : Sign) (z : Point 3 × Sphere) : ℂ :=
  Complex.I * ((P.legD j (P.u ε z.2) z.1 : ℝ) : ℂ)

theorem capVolume_mem (L : ℝ) : ∀ᵐ z ∂P.capVolume L, z.1 ∈ Impulse.cylinder S L := by
  refine Measure.quasiMeasurePreserving_fst.ae ((P.volumeOn_ac _).ae_le ?_)
  exact ae_restrict_mem (Impulse.cylinder_measurable S L)

/-- Continuous functions on the closed slab times the sphere are measurable. -/
theorem cap_measurable {E : Type*} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [SecondCountableTopologyEither (Point 3 × Sphere) E] {f : Point 3 × Sphere → E}
    (hf : ContinuousOn f (strip 0 S ×ˢ univ)) (L : ℝ) : AEStronglyMeasurable f (P.capVolume L) := by
  have h := hf.aestronglyMeasurable (μ := P.capVolume L)
    ((strip_measurable S).prod MeasurableSet.univ)
  rwa [Measure.restrict_eq_self_of_ae_mem] at h
  exact (P.capVolume_mem L).mono fun z hz => ⟨cylinder_strip L hz,mem_univ _⟩

variable {P} (H : P.Eikonal)
include H

namespace Eikonal

/-- `|e_ju| ≤ |du|` for `0 ≤ j ≤ 3`. -/
theorem leg_le (j : Fin 4) (ε : Sign) (θ : Sphere) {p : Point 3} (hp : p ∈ strip 0 S) :
    |P.legD j (P.u ε θ) p| ≤ ‖P.grad (P.u ε θ) p‖ := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [legD_zero,H.signed ε θ hp,abs_mul,abs_norm]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rcases ε.property with h | h <;> rw [h] <;> norm_num
  · exact PiLp.norm_apply_le (P.grad (P.u ε θ) p) i

/-- The substitution of the level along one normal line. -/
theorem time_line (ε : Sign) (θ : Sphere) (x : Space) (p : ℝ → ℝ≥0∞) :
    ∫⁻ t in Icc 0 S, ENNReal.ofReal (P.n (t,x) * ‖P.grad (P.u ε θ) (t,x)‖) * p (P.u ε θ (t,x)) ≤
      ∫⁻ v, p v := by
  have hs {t : ℝ} (ht : t ∈ Icc 0 S) : ((t,x) : Point 3) ∈ strip 0 S := ⟨ht,mem_univ x⟩
  have hu := (P.smooth_u ε).fixed H.pos θ
  have hc : ContinuousOn (fun t : ℝ => P.u ε θ (t,x)) (Icc 0 S) :=
    hu.continuousOn.comp (f := fun t : ℝ => ((t,x) : Point 3)) (by fun_prop) fun t ht => hs ht
  let d (t : ℝ) : ℝ := P.n (t,x) * P.normal (P.u ε θ) (t,x)
  have he {t : ℝ} (ht : t ∈ Icc 0 S) :
      d t = -ε.val * (P.n (t,x) * ‖P.grad (P.u ε θ) (t,x)‖) := by
    change P.n (t,x) * P.normal (P.u ε θ) (t,x) = _
    rw [H.signed ε θ (hs ht)]
    ring
  have hp {t : ℝ} (ht : t ∈ Icc 0 S) : 0 < P.n (t,x) * ‖P.grad (P.u ε θ) (t,x)‖ :=
    mul_pos (P.lapse_pos (hs ht)) (H.slope_pos ε θ (hs ht))
  have hd : ∀ t ∈ Ioo 0 S, HasDerivAt (fun t => P.u ε θ (t,x)) (d t) t := fun t ht => by
    have hm : MapsTo (fun s : ℝ => ((s,x) : Point 3)) (Icc 0 S) (strip 0 S) := fun s h => hs h
    have h := ((hu.differentiableOn (by simp) _ (hs (Ioo_subset_Icc_self ht))).comp t
      (by fun_prop : DifferentiableWithinAt ℝ (fun s : ℝ => ((s,x) : Point 3)) (Icc 0 S) t)
        hm).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hn := (P.lapse_pos (hs (Ioo_subset_Icc_self ht))).ne'
    have h' : d t = timeD 0 S (P.u ε θ) (t,x) := by
      change P.n (t,x) * ((P.n (t,x))⁻¹ • timeD 0 S (P.u ε θ) (t,x)) = _
      rw [smul_eq_mul,mul_inv_cancel_left₀ hn]
    rw [h']
    exact h
  have hg : (∀ t ∈ Ioo 0 S, 0 < d t) ∨ ∀ t ∈ Ioo 0 S, d t < 0 := by
    rcases ε.property with h | h
    · refine .inl fun t ht => ?_
      rw [he (Ioo_subset_Icc_self ht),h]
      linarith [hp (Ioo_subset_Icc_self ht)]
    · refine .inr fun t ht => ?_
      rw [he (Ioo_subset_Icc_self ht),h]
      linarith [hp (Ioo_subset_Icc_self ht)]
  obtain ⟨h₁,h₂⟩ := Atoms.slicing H.pos.le hc hd hg p
  refine (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_).trans_le (h₁.trans_le h₂)
  have ha : |d t| = P.n (t,x) * ‖P.grad (P.u ε θ) (t,x)‖ := by
    rw [he ht,abs_mul,abs_of_pos (hp ht)]
    rcases ε.property with h | h <;> rw [h] <;> norm_num
  simp only [ha]

variable (ε : Sign) (L : ℝ)

theorem level_measurable : AEMeasurable (P.level ε) (P.capVolume L) :=
  measurable_snd.aemeasurable.prodMk
    (P.cap_measurable ((P.smooth_u ε).continuous H.pos) L).aemeasurable

theorem slope_measurable :
    AEMeasurable (fun z : Point 3 × Sphere => ENNReal.ofReal ‖P.grad (P.u ε z.2) z.1‖)
      (P.capVolume L) :=
  (P.cap_measurable (P.slope_continuous H.pos ε) L).aemeasurable.ennreal_ofReal

theorem pull_measurable {p : Sphere × ℝ → ℝ≥0∞} (hp : Measurable p) : AEMeasurable
    (fun z => ENNReal.ofReal ‖P.grad (P.u ε z.2) z.1‖ * p (P.level ε z)) (P.capVolume L) :=
  (H.slope_measurable ε L).mul (hp.comp_aemeasurable (H.level_measurable ε L))

/-- The integral of `|du| p(ω,u)` over the cylinder and the sphere is at most a multiple of
`∫p dωdv`. -/
theorem level_bound {C : ℝ} (hC : ∀ p ∈ Impulse.cylinder S L, √(P.g p).det ≤ C)
    {p : Sphere × ℝ → ℝ≥0∞} (hp : Measurable p) :
    ∫⁻ z, ENNReal.ofReal ‖P.grad (P.u ε z.2) z.1‖ * p (P.level ε z) ∂P.capVolume L ≤
      ENNReal.ofReal C * volume (cube L) * ∫⁻ w, p w ∂product := by
  have hθ (θ : Sphere) : ∫⁻ y, ENNReal.ofReal ‖P.grad (P.u ε θ) y‖ * p (θ,P.u ε θ y)
      ∂P.volumeOn (Impulse.cylinder S L) ≤
        ENNReal.ofReal C * volume (cube L) * ∫⁻ v, p (θ,v) := by
    let f (y : Point 3) : ℝ≥0∞ :=
      ENNReal.ofReal (P.n y * ‖P.grad (P.u ε θ) y‖) * p (θ,P.u ε θ y)
    have hi : ContinuousOn (fun y : Point 3 => ((y,θ) : Point 3 × Sphere)) (strip 0 S) := by
      fun_prop
    have hf : AEMeasurable f (volume.restrict (Impulse.cylinder S L)) := by
      have h₁ : ContinuousOn (fun y => P.n y * ‖P.grad (P.u ε θ) y‖) (Impulse.cylinder S L) :=
        (P.smooth_n.continuousOn.mul ((P.slope_continuous H.pos ε).comp hi
          fun y hy => ⟨hy,mem_univ θ⟩)).mono (cylinder_strip L)
      have h₂ : ContinuousOn (P.u ε θ) (Impulse.cylinder S L) :=
        ((P.smooth_u ε).fixed H.pos θ).continuousOn.mono (cylinder_strip L)
      exact (h₁.aemeasurable (Impulse.cylinder_measurable S L)).ennreal_ofReal.mul
        (hp.comp_aemeasurable (aemeasurable_const.prodMk
          (h₂.aemeasurable (Impulse.cylinder_measurable S L))))
    have hd : AEMeasurable (fun y => ENNReal.ofReal (P.ρ y))
        (volume.restrict (Impulse.cylinder S L)) :=
      (P.density_ae.mono_measure (Measure.restrict_mono (cylinder_strip L) le_rfl)).ennreal_ofReal
    rw [volumeOn,lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hd
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc _ ≤ ∫⁻ y in Impulse.cylinder S L, ENNReal.ofReal C * f y := by
          refine setLIntegral_mono_ae' (Impulse.cylinder_measurable S L) (.of_forall fun y hy => ?_)
          have hn := (P.lapse_pos (cylinder_strip L hy)).le
          change ENNReal.ofReal (P.n y * √(P.g y).det) *
            (ENNReal.ofReal ‖P.grad (P.u ε θ) y‖ * p (θ,P.u ε θ y)) ≤ _
          rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg hn (Real.sqrt_nonneg _)),
            ← ENNReal.ofReal_mul ((Real.sqrt_nonneg _).trans (hC y hy))]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          calc _ = √(P.g y).det * (P.n y * ‖P.grad (P.u ε θ) y‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hC y hy) (mul_nonneg hn (norm_nonneg _))
      _ = ENNReal.ofReal C * ∫⁻ y in Impulse.cylinder S L, f y := lintegral_const_mul'' _ hf
      _ ≤ ENNReal.ofReal C * (volume (cube L) * ∫⁻ v, p (θ,v)) := by
          refine mul_le_mul_right ?_ _
          rw [Impulse.cylinder_measure] at hf ⊢
          rw [lintegral_prod_symm _ hf]
          refine (lintegral_mono fun x => H.time_line ε θ x fun v => p (θ,v)).trans_eq ?_
          rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
      _ = _ := (mul_assoc _ _ _).symm
  rw [lintegral_prod_symm _ (H.pull_measurable ε L hp)]
  refine (lintegral_mono hθ).trans_eq ?_
  rw [lintegral_const_mul _ hp.lintegral_prod_right',lintegral_prod _ hp.aemeasurable]

/-- The weights and the level maps satisfy one bound for all j and both signs. -/
theorem exists_weighted : ∃ C : ℝ, ∀ (j : Fin 4) (ε : Sign),
    WeightedMap (P.weight j ε) (P.level ε) (P.capVolume L) product C := by
  obtain ⟨M,hM,hs⟩ := P.exists_slope H.pos L
  obtain ⟨C,hC⟩ := (Impulse.cylinder_compact S L).exists_bound_of_continuousOn
    ((smooth_det P.smooth_g).continuousOn.sqrt.mono (cylinder_strip L))
  have hC' (p) (hp : p ∈ Impulse.cylinder S L) : √(P.g p).det ≤ |C| :=
    (le_abs_self _).trans ((hC p hp).trans (le_abs_self _))
  have hv : volume (cube L) ≠ ⊤ := (cube_compact L).measure_lt_top.ne
  refine ⟨√(M * (|C| * (volume (cube L)).toReal)),fun j ε => ⟨Real.sqrt_nonneg _,?_,
    H.level_measurable ε L,?_,fun p hp => ?_⟩⟩
  · exact aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (P.cap_measurable (P.frame_continuous H.pos ε j) L))
  · refine Measure.AbsolutelyContinuous.mk fun N hN h₀ => ?_
    have hi : Measurable (N.indicator fun _ => (1:ℝ≥0∞)) := measurable_const.indicator hN
    have h := H.level_bound ε L hC' hi
    rw [lintegral_indicator hN,setLIntegral_const,h₀,mul_zero,mul_zero,nonpos_iff_eq_zero,
      lintegral_eq_zero_iff' (H.pull_measurable ε L hi)] at h
    rw [Measure.map_apply_of_aemeasurable (H.level_measurable ε L) hN]
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [h,P.capVolume_mem L] with z hz hm hn
    have hz' : ENNReal.ofReal ‖P.grad (P.u ε z.2) z.1‖ *
        N.indicator (fun _ => (1:ℝ≥0∞)) (P.level ε z) = 0 := hz
    rw [indicator_of_mem (show P.level ε z ∈ N from hn),mul_one,ENNReal.ofReal_eq_zero] at hz'
    exact (H.slope_pos ε z.2 (cylinder_strip L hm)).not_ge hz'
  · have hk : ENNReal.ofReal √(M * (|C| * (volume (cube L)).toReal)) ^ 2 =
        ENNReal.ofReal M * (ENNReal.ofReal |C| * volume (cube L)) := by
      have h₀ : 0 ≤ M * (|C| * (volume (cube L)).toReal) := by positivity
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt h₀,ENNReal.ofReal_mul hM,
        ENNReal.ofReal_mul (abs_nonneg C),ENNReal.ofReal_toReal hv]
    rw [hk,mul_assoc]
    refine le_trans ?_ (mul_le_mul_right (H.level_bound ε L hC' hp) _)
    rw [← lintegral_const_mul'' _ (H.pull_measurable ε L hp)]
    refine lintegral_mono_ae ((P.capVolume_mem L).mono fun z hz => ?_)
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    have hw : ‖P.weight j ε z‖ₑ = ENNReal.ofReal |P.legD j (P.u ε z.2) z.1| := by
      rw [weight,enorm_mul,← ofReal_norm,← ofReal_norm,Complex.norm_I,ENNReal.ofReal_one,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    have hg := H.leg_le j ε z.2 (cylinder_strip L hz)
    rw [hw,← ENNReal.ofReal_pow (abs_nonneg _),← ENNReal.ofReal_mul hM]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ‖P.grad (P.u ε z.2) z.1‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hg 2
      _ = ‖P.grad (P.u ε z.2) z.1‖ * ‖P.grad (P.u ε z.2) z.1‖ := sq _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hs ε z.2 z.1 hz) (norm_nonneg _)

theorem weighted (j : Fin 4) :
    WeightedMap (P.weight j ε) (P.level ε) (P.capVolume L) product (H.exists_weighted L).choose :=
  (H.exists_weighted L).choose_spec j ε

/-- The operator `P_{Y,j,σ}f(y,ω) = i(e_ju_{σ,ω})(y)(𝒫f)(ω,u_{σ,ω}(y))` on `Y = [0,S] × [-L,L]³`. -/
def cap (j : Fin 4) : W →L[ℂ] Lp ℂ 2 (P.capVolume L) := (H.weighted ε L j).map.comp transform

/-- The operator `M_{Y,j,σ}f = ∫P_{Y,j,σ}f dω`. -/
def capIntegral (j : Fin 4) : W →L[ℂ] Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L)) :=
  (partialIntegral _ _).comp (H.cap ε L j)

/-- The formula for the first operator, for every version of the transform. -/
theorem cap_ae (j : Fin 4) {f : W} {g : Sphere × ℝ → ℂ} (h : transform f =ᵐ[product] g) :
    H.cap ε L j f =ᵐ[P.capVolume L] fun z => P.weight j ε z * g (P.level ε z) :=
  (H.weighted ε L j).map_ae h

/-- The formula for the second operator, for every version of the transform. -/
theorem capIntegral_ae (j : Fin 4) {f : W} {g : Sphere × ℝ → ℂ} (h : transform f =ᵐ[product] g) :
    H.capIntegral ε L j f =ᵐ[P.volumeOn (Impulse.cylinder S L)]
      fun y => ∫ θ, P.weight j ε (y,θ) * g (P.level ε (y,θ)) ∂Angular.σ :=
  partialIntegral_ae (H.cap_ae ε L j h)

/-- The angular integral converges absolutely at almost every point of the cylinder. -/
theorem cap_integrable (j : Fin 4) {f : W} {g : Sphere × ℝ → ℂ} (h : transform f =ᵐ[product] g) :
    ∀ᵐ y ∂P.volumeOn (Impulse.cylinder S L),
      Integrable (fun θ => P.weight j ε (y,θ) * g (P.level ε (y,θ))) Angular.σ :=
  partial_integrable ((Lp.memLp (H.cap ε L j f)).ae_eq (H.cap_ae ε L j h))

/-- One finite constant bounds the angular integrals of the moduli for all j and both signs. -/
theorem exists_cap_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ (j : Fin 4) (ε : Sign) (f : W),
    eLpNorm (fun y => ∫⁻ θ, ‖H.cap ε L j f (y,θ)‖ₑ ∂Angular.σ) 2
        (P.volumeOn (Impulse.cylinder S L)) ≤ ENNReal.ofReal (√(4 * π) * ‖H.cap ε L j f‖) ∧
      √(4 * π) * ‖H.cap ε L j f‖ ≤ D * ‖f‖ := by
  have hC := (H.weighted ⟨1,.inr rfl⟩ L 0).nonneg
  refine ⟨√(4 * π) * ((H.exists_weighted L).choose * √(2 * π)),by positivity,fun j ε f => ⟨?_,?_⟩⟩
  · refine (partial_bound (Lp.memLp (H.cap ε L j f)).1).trans_eq ?_
    rw [Angular.sphere_mass_ennreal,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow,ENNReal.ofReal_mul (Real.sqrt_nonneg _),Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp _).2.ne]
  · rw [mul_assoc,mul_assoc,← norm_transform]
    exact mul_le_mul_of_nonneg_left ((H.weighted ε L j).norm_map_le _) (Real.sqrt_nonneg _)

end Eikonal

end Product

end Curvature.ProductSlab.FixedPhase
