import Curvature.ProductSlab.Atoms.Local
import Curvature.ProductSlab.Impulse.FrameMaps

/-!
# The local limits are weak derivatives

The proof part of Definition `st:fm163-1:atom-data`. The pairing with a fixed test is continuous on
`L²(D,dℳ)`, and the core fields are smooth. Hence `e_ie_kPh` is the weak derivative along `e_i` of
the field `e_kPh`, for all h in the spectral space. If the atoms are realized by distributions which
depend continuously on h and are the smooth integrals on the core, the local limits are their weak
derivatives.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv Topology Matrix.Norms.L2Operator

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open _root_.Curvature.Sobolev (HasWeakDeriv axis hasWeakDeriv_of_contDiffOn)
open Impulse (SmoothPair along along_function smooth_component)
open Restart.Completed (apply_eq_sum mulDist mulDist_apply mulTest ofFunction ofFunction_apply)
open Wave (Point)
open Wave.Normal

/-- The pairing with a bounded weight is continuous on `L²` with a positive density. -/
theorem weighted_test {α : Type*} [MeasurableSpace α] {μ : Measure α} {ρ w : α → ℝ}
    (hρ : AEMeasurable ρ μ) (h₀ : ∀ᵐ x ∂μ, 0 < ρ x)
    (hw : MemLp (fun x => ((w x / ρ x : ℝ) : ℂ)) 2 (μ.withDensity fun x => ENNReal.ofReal (ρ x))) :
    Continuous fun F : Lp ℂ 2 (μ.withDensity fun x => ENNReal.ofReal (ρ x)) =>
      ∫ x, w x • F x ∂μ := by
  refine (innerSL ℂ (hw.toLp _)).continuous.congr fun F => ?_
  change inner ℂ (hw.toLp _) F = _
  rw [L2.inner_def]
  have h₁ : ∫ x, inner ℂ (hw.toLp _ x) (F x) ∂(μ.withDensity fun x => ENNReal.ofReal (ρ x)) =
      ∫ x, (w x / ρ x) • F x ∂(μ.withDensity fun x => ENNReal.ofReal (ρ x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply,Complex.conj_ofReal,Complex.real_smul,mul_comm]
  rw [h₁,integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [h₀] with x hx
  rw [ENNReal.toReal_ofReal hx.le,smul_smul,mul_div_cancel₀ _ hx.ne']

section Along

variable {O : Opens (Point 3)} {e : Point 3 → Space} (he : ContDiffOn ℝ ∞ e O)

theorem along_apply (T : 𝓓'(O, ℂ)) (φ : 𝓓(O, ℝ)) : along he T φ =
    ∑ a, T (-∂_{((0:ℝ),axis a)} (mulTest (smooth_component he a) φ)) := by
  have h (U V : 𝓓'(O, ℂ)) : (U + V) φ = U φ + V φ := rfl
  rw [along,Fin.sum_univ_three,Fin.sum_univ_three,h,h]
  simp only [mulDist_apply,Distribution.lineDerivOp_apply_apply]

theorem along_continuous {X : Type*} [TopologicalSpace X] {T : X → 𝓓'(O, ℂ)}
    (hT : ∀ φ, Continuous fun h => T h φ) (φ : 𝓓(O, ℝ)) :
    Continuous fun h => along he (T h) φ := by
  simp only [along_apply]
  exact continuous_finsetSum _ fun a _ => hT _

end Along

namespace Product

variable {S : ℝ} (P : Product S)

theorem smooth_frame (i : Fin 3) : ContDiffOn ℝ ∞ (P.e i) (openStrip 0 S) :=
  (P.smooth_e i).mono openStrip_subset

theorem ac_volumeOn {B : Set (Point 3)} (hs : B ⊆ strip 0 S) :
    volume.restrict B ≪ P.volumeOn B := by
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (P.density_ae.mono_measure (Measure.restrict_mono hs le_rfl)).ennreal_ofReal
  · refine ae_mono (Measure.restrict_mono hs le_rfl) ?_
    exact ae_restrict_of_forall_mem (strip_measurable S) fun p hp =>
      (ENNReal.ofReal_pos.mpr (P.density_pos hp)).ne'

theorem finite_volume {B : Set (Point 3)} (hB : IsCompact B) (hs : B ⊆ strip 0 S) :
    IsFiniteMeasure (P.volumeOn B) :=
  isFiniteMeasure_withDensity_ofReal
    ((P.density_smooth.continuousOn.mono hs).integrableOn_compact hB).2

/-- Continuous functions on the closed slab are in every local space. -/
theorem local_continuous {v : Point 3 → ℂ} (hc : ContinuousOn v (strip 0 S)) (q : ℝ≥0∞) (L : ℝ) :
    MemLp v q (P.volumeOn (Impulse.cylinder S L)) := by
  haveI := P.finite_volume (Impulse.cylinder_compact S L) (cylinder_strip L)
  obtain ⟨C,hC⟩ := (Impulse.cylinder_compact S L).exists_bound_of_continuousOn
    (hc.mono (cylinder_strip L))
  exact .of_bound (P.measurable_on hc (cylinder_strip L)) C ((P.volumeOn_ac _).ae_le
    (ae_restrict_of_forall_mem (Impulse.cylinder_measurable S L) hC))

theorem test_square {φ : Point 3 → ℝ} (hφ : Continuous φ) (L : ℝ) :
    MemLp (fun p => ((φ p / P.ρ p : ℝ) : ℂ)) 2 (P.volumeOn (Impulse.cylinder S L)) :=
  P.local_continuous (Complex.continuous_ofReal.comp_continuousOn (hφ.continuousOn.div
    P.density_smooth.continuousOn fun _ hp => (P.density_pos hp).ne')) 2 L

/-- The pairing of `L²(D,dℳ)` with a fixed continuous function. -/
theorem pairing_continuous {φ : Point 3 → ℝ} (hφ : Continuous φ) (L : ℝ) :
    Continuous fun F : Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L)) =>
      ∫ p in Impulse.cylinder S L, φ p • F p :=
  weighted_test (P.density_ae.mono_measure (Measure.restrict_mono (cylinder_strip L) le_rfl))
    (ae_restrict_of_forall_mem (Impulse.cylinder_measurable S L)
      fun _ hp => P.density_pos (cylinder_strip L hp)) (P.test_square hφ L)

/-- Local integrability for `dℳ` implies local integrability for the coordinates. -/
theorem locally_coordinates {v : Point 3 → ℂ}
    (hv : ∀ L, Integrable v (P.volumeOn (Impulse.cylinder S L))) :
    LocallyIntegrableOn v (openStrip 0 S) volume := by
  refine (locallyIntegrableOn_iff (openStrip 0 S).isOpen.isLocallyClosed).mpr fun B hB hc => ?_
  obtain ⟨L,hL⟩ := exists_cylinder hc (hB.trans openStrip_subset)
  refine IntegrableOn.mono_set ?_ hL
  have hs := cylinder_strip (S := S) L
  have hd : AEMeasurable P.ρ (volume.restrict (Impulse.cylinder S L)) :=
    P.density_ae.mono_measure (Measure.restrict_mono hs le_rfl)
  have h₁ := (integrable_withDensity_iff_integrable_smul₀' hd.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp (hv L)
  have hi : ContinuousOn (fun p => (P.ρ p)⁻¹) (Impulse.cylinder S L) :=
    (P.density_smooth.continuousOn.mono hs).inv₀ fun p hp => (P.density_pos (hs hp)).ne'
  obtain ⟨C,hC⟩ := (Impulse.cylinder_compact S L).exists_bound_of_continuousOn hi
  refine (h₁.bdd_smul C (hi.aestronglyMeasurable (Impulse.cylinder_measurable S L))
    (ae_restrict_of_forall_mem (Impulse.cylinder_measurable S L) hC)).congr ?_
  filter_upwards [ae_restrict_mem (Impulse.cylinder_measurable S L)] with p hp
  have h₀ := P.density_pos (hs hp)
  change (P.ρ p)⁻¹ • (ENNReal.ofReal (P.ρ p)).toReal • v p = v p
  rw [ENNReal.toReal_ofReal h₀.le,smul_smul,inv_mul_cancel₀ h₀.ne',one_smul]

/-- Local square integrability for `dℳ` implies local integrability for the coordinates. -/
theorem locally_integrable {v : Point 3 → ℂ}
    (hv : ∀ L, MemLp v 2 (P.volumeOn (Impulse.cylinder S L))) :
    LocallyIntegrableOn v (openStrip 0 S) volume := by
  refine P.locally_coordinates fun L => ?_
  haveI := P.finite_volume (Impulse.cylinder_compact S L) (cylinder_strip L)
  exact (hv L).integrable one_le_two

/-- The distribution of a locally square integrable function in terms of a class on a cylinder. -/
theorem test_class {v : Point 3 → ℂ} (hv : ∀ L, MemLp v 2 (P.volumeOn (Impulse.cylinder S L)))
    (φ : 𝓓(openStrip 0 S, ℝ)) {L : ℝ} (hL : tsupport φ ⊆ Impulse.cylinder S L)
    {F : Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L))}
    (hF : v =ᵐ[P.volumeOn (Impulse.cylinder S L)] F) :
    ofFunction volume (openStrip 0 S) v φ = ∫ p in Impulse.cylinder S L, φ p • F p := by
  rw [ofFunction_apply (P.locally_integrable hv),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hp (hL h),zero_smul]]
  refine integral_congr_ae ?_
  filter_upwards [(P.ac_volumeOn (cylinder_strip L)).ae_le hF] with p hp
  rw [hp]

/-- The slice derivative in terms of the derivative on the open slab. -/
theorem d_open {v : Point 3 → ℂ} (hv : ContDiffOn ℝ ∞ v (strip 0 S)) (i : Fin 3) {p : Point 3}
    (hp : p ∈ openStrip 0 S) : P.d i v p = ∑ a, P.e i p a • fderiv ℝ v p ((0:ℝ),axis a) := by
  have hd : HasFDerivAt v (fderiv ℝ v p) ((fun y : Space => ((p.1,y) : Point 3)) p.2) :=
    ((hv.contDiffAt (mem_of_superset ((openStrip 0 S).isOpen.mem_nhds hp)
      openStrip_subset)).differentiableAt (by simp)).hasFDerivAt
  have h : fderiv ℝ (fun y : Space => v (p.1,y)) p.2 =
      (fderiv ℝ v p).comp (ContinuousLinearMap.inr ℝ ℝ Space) :=
    (hd.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  rw [d,h,apply_eq_sum _ (P.e i p)]
  rfl

/-- For smooth functions the weak derivative along `e_i` is the classical one. -/
theorem along_smooth {v : Point 3 → ℂ} (hv : ContDiffOn ℝ ∞ v (strip 0 S)) (i : Fin 3) :
    along (P.smooth_frame i) (ofFunction volume (openStrip 0 S) v) =
      ofFunction volume (openStrip 0 S) (P.d i v) := by
  refine (along_function _ fun a => hasWeakDeriv_of_contDiffOn
    ((hv.mono openStrip_subset).of_le (by simp)) _).trans (ofFunction_congr ?_ ?_).symm
  · exact fun p hp => P.d_open hv i hp
  · exact ((P.d_smooth hv i).continuousOn.mono openStrip_subset).locallyIntegrableOn
      (openStrip 0 S).isOpen.measurableSet

end Product

namespace AtomData

variable {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X)

/-- The fields are square integrable on every cylinder. -/
theorem dP_square (i k : Fin 3) (h : X) (L : ℝ) :
    MemLp (D.dP i h) 2 (P.volumeOn (Impulse.cylinder S L)) ∧
      MemLp (D.d₂P i k h) 2 (P.volumeOn (Impulse.cylinder S L)) :=
  ⟨(Lp.memLp _).ae_eq (D.dP_ae L i k h).1.symm,(Lp.memLp _).ae_eq (D.dP_ae L i k h).2.symm⟩

/-- The fields depend continuously on h as distributions. -/
theorem dP_continuous (i k : Fin 3) (φ : 𝓓(openStrip 0 S, ℝ)) :
    (Continuous fun h => ofFunction volume (openStrip 0 S) (D.dP i h) φ) ∧
      Continuous fun h => ofFunction volume (openStrip 0 S) (D.d₂P i k h) φ := by
  obtain ⟨L,hL⟩ := exists_cylinder φ.hasCompactSupport.isCompact
    (φ.tsupport_subset.trans openStrip_subset)
  have hp := P.pairing_continuous φ.continuous L
  exact ⟨(hp.comp (D.first L i).continuous).congr fun h =>
      (P.test_class (fun L => (D.dP_square i k h L).1) φ hL (D.dP_ae L i k h).1).symm,
    (hp.comp (D.second L i k).continuous).congr fun h =>
      (P.test_class (fun L => (D.dP_square i k h L).2) φ hL (D.dP_ae L i k h).2).symm⟩

/-- On the core the distributions of the fields are those of the classical derivatives. -/
theorem dP_dist (i k : Fin 3) (h : X) (f : Space → ℂ × ℂ) (hf : SmoothPair f)
    (he : D.spectral h =ᵐ[volume] f) :
    ofFunction volume (openStrip 0 S) (D.dP i h) =
        ofFunction volume (openStrip 0 S) (P.d i (P.atom D.R f)) ∧
      ofFunction volume (openStrip 0 S) (D.d₂P i k h) =
        ofFunction volume (openStrip 0 S) (P.d i (P.d k (P.atom D.R f))) := by
  have ho {v w : Point 3 → ℂ} (h : v =ᵐ[P.vol] w) : v =ᵐ[volume.restrict (openStrip 0 S)] w :=
    ae_mono (Measure.restrict_mono openStrip_subset le_rfl) ((P.ac_volumeOn Subset.rfl).ae_le h)
  exact ⟨Impulse.ofFunction_ae (ho (D.dP_core i k h f hf he).1)
      (P.locally_integrable fun L => (D.dP_square i k h L).1),
    Impulse.ofFunction_ae (ho (D.dP_core i k h f hf he).2)
      (P.locally_integrable fun L => (D.dP_square i k h L).2)⟩

/-- Distributions which depend continuously on h are determined by the core. -/
theorem dist_ext {T T' : X → 𝓓'(openStrip 0 S, ℂ)} (hT : ∀ φ, Continuous fun h => T h φ)
    (hT' : ∀ φ, Continuous fun h => T' h φ)
    (he : ∀ h f, SmoothPair f → D.spectral h =ᵐ[volume] f → T h = T' h) (h : X) : T h = T' h := by
  ext φ
  refine congrFun (Continuous.ext_on D.core_dense (hT φ) (hT' φ) ?_) h
  rintro k ⟨f,hf,hk⟩
  exact congrArg (· φ) (he k f hf hk)

/-- The second local limit is the weak derivative along `e_i` of the first. -/
theorem weak_second (i k : Fin 3) (h : X) :
    along (P.smooth_frame i) (ofFunction volume (openStrip 0 S) (D.dP k h)) =
      ofFunction volume (openStrip 0 S) (D.d₂P i k h) := by
  refine D.dist_ext (along_continuous _ fun φ => (D.dP_continuous k i φ).1)
    (fun φ => (D.dP_continuous i k φ).2) (fun h f hf he => ?_) h
  rw [(D.dP_dist k i h f hf he).1,(D.dP_dist i k h f hf he).2]
  exact P.along_smooth (P.d_smooth (P.atom_smooth hf D.R) k) i

/-- A distribution on the open slab realizes the atom of h if the local limits are its weak spatial
derivatives. -/
structure Realizes (T : 𝓓'(openStrip 0 S, ℂ)) (h : X) : Prop where
  first : ∀ i, along (P.smooth_frame i) T = ofFunction volume (openStrip 0 S) (D.dP i h)
  second : ∀ i k, along (P.smooth_frame i) (along (P.smooth_frame k) T) =
    ofFunction volume (openStrip 0 S) (D.d₂P i k h)

variable {D} in
/-- The condition on the second derivatives follows from the first derivatives. -/
theorem Realizes.of_first {T : 𝓓'(openStrip 0 S, ℂ)} {h : X}
    (ht : ∀ i, along (P.smooth_frame i) T = ofFunction volume (openStrip 0 S) (D.dP i h)) :
    D.Realizes T h := ⟨ht,fun i k => by rw [ht k,D.weak_second]⟩

/-- A continuous extension of the core atoms as distributions has the local limits as its weak
derivatives. -/
theorem realizes {T : X → 𝓓'(openStrip 0 S, ℂ)} (hT : ∀ φ, Continuous fun h => T h φ)
    (hc : ∀ h f, SmoothPair f → D.spectral h =ᵐ[volume] f →
      T h = ofFunction volume (openStrip 0 S) (P.atom D.R f)) (h : X) : D.Realizes (T h) h := by
  refine Realizes.of_first fun i => D.dist_ext (along_continuous _ hT)
    (fun φ => (D.dP_continuous i i φ).1) (fun h f hf he => ?_) h
  rw [hc h f hf he,(D.dP_dist i i h f hf he).1]
  exact P.along_smooth (P.atom_smooth hf D.R) i

end AtomData

end Curvature.ProductSlab.FixedPhase
