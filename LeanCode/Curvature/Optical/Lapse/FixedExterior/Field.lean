import Curvature.Optical.Lapse.FixedExterior.Operator
import Curvature.Optical.PhaseSlab.Faces

/-!
# Convergence and measurability of the exterior operator

Input for `st:lapse:fixed-exterior:bound`. At every point of the slab the symbol is a continuous
function of the angle, hence bounded, and a square integrable datum in an annulus is integrable.
The integral therefore converges absolutely. Its components in any chart, and its length, are Borel
functions on the closed slab, by Fubini's theorem in the exterior chart and zero off the chart.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev Mixed
open AngularGeometry
open AngularGeometry.NormalSlab hiding region volume
open SlabCalculus hiding first
open Angular (Space Sphere)
open Atlas (differential)
open Buffer (coefMatrix)
open Chart (Form Lin)
open ClosedData (coords)
open Initial.Continuity (frame)
open PhaseSlab (size space)

section Joint
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set V} {f : V × Sphere → E}

theorem JointOn.at_point (hf : JointOn K f) {v : V} (hv : v ∈ K) :
    Continuous fun θ => f (v,θ) :=
  continuousOn_univ.mp (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ _ => ⟨hv,mem_univ _⟩)

theorem JointOn.borel [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace E] [BorelSpace E] (hf : JointOn K f) :
    Measurable fun z : ↥K × Sphere => f (z.1.val,z.2) := by
  refine Continuous.measurable ?_
  have h : Continuous fun z : ↥K × Sphere => (z.1.val,z.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact continuousOn_univ.mp (hf.continuousOn.comp h.continuousOn
    fun z _ => ⟨z.1.property,mem_univ _⟩)

end Joint

/-- A Borel datum in `L²(ℝ³)` which vanishes off the annulus `{s₀ ≤ |ξ| ≤ s₁}`, `0 < s₀ < s₁`. -/
structure AnnulusDatum (s₀ s₁ : ℝ) (h : Space → ℂ) : Prop where
  lower : 0 < s₀
  upper : s₀ < s₁
  borel : Measurable h
  support : ∀ ξ, h ξ ≠ 0 → ξ ∈ annulus s₀ s₁
  square : MemLp h 2 volume

namespace AnnulusDatum
variable {s₀ s₁ : ℝ} {h : Space → ℂ} (d : AnnulusDatum s₀ s₁ h)
include d

theorem integrable : Integrable h := by
  have hm : MeasurableSet (annulus s₀ s₁) := (annulus_closed s₀ s₁).measurableSet
  have h1 : IntegrableOn h (annulus s₀ s₁) := by
    haveI : IsFiniteMeasure (volume.restrict (annulus s₀ s₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact annulus_finite s₀ s₁⟩
    exact (d.square.restrict _).integrable one_le_two
  refine (integrableOn_iff_integrable_of_support_subset fun ξ hξ => ?_).mp h1
  exact d.support ξ hξ

theorem ne_zero {ξ : Space} (hξ : ξ ∈ annulus s₀ s₁) : ξ ≠ 0 := by
  rintro rfl
  have h1 : s₀ ≤ ‖(0:Space)‖ := hξ.1
  rw [norm_zero] at h1
  exact absurd d.lower (not_lt.mpr h1)

end AnnulusDatum

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]

/-- A smooth cutoff on the slice with support in the chart in `{r ≥ 2R₁}` and with derivatives
through order four bounded by `B`. -/
structure ExteriorCutoff (χ : OpenPartialHomeomorph M Space) (B R₁ : ℝ) (q : M → ℂ) : Prop where
  smooth : ContMDiff 𝓘(ℝ,Space) 𝓘(ℝ,ℂ) ∞ q
  support : ∀ x, q x ≠ 0 → x ∈ χ.source ∧ 2 * R₁ ≤ ‖χ x‖
  bound : ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ y ∈ χ.target,
    ‖derivs axis γ (fun y => q (χ.symm y)) y‖ ≤ B

variable {J : Time.Domain} {D : NormalSlab J Space M} {χ : OpenPartialHomeomorph M Space}
    {u : ℝ × M × Sphere → ℝ} {R₀ R₁ B s₀ s₁ : ℝ} {z : ℝ × Space} {p : ℝ × M} {θ : Sphere}
    {q : M → ℂ} {h : Space → ℂ} {m r : ℕ}

variable (J) in
/-- A complex tensor field on the closed slab is Borel if its components in every chart are. -/
def BorelSection [MeasurableSpace M] (T : ℝ × M → (ℝ × Space) [×r]→L[ℝ] ℂ) : Prop :=
  ∀ ξ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ M, ∀ v : Fin r → ℝ × Space,
    Measurable fun p : ↥(J.carrier ×ˢ ξ.source) => T p fun i => (NormalSlab.frame ξ p).inverse (v i)

theorem symbol_zero (hq : q p.2 = 0) : symbol D u q m r p = 0 := by
  funext θ
  rw [symbol,scalarSymbol,hq,zero_mul,zero_mul]
  exact zero_smul ℂ (power r (D.metric p (opticalNormal D u p θ)))

theorem operator_zero (hq : q p.2 = 0) : operator D u q m r h p = 0 := by
  rw [operator,symbol_zero hq,synthesis]
  refine integral_eq_zero_of_ae (.of_forall fun ξ => ?_)
  rw [integrand]
  split_ifs
  · rfl
  · exact smul_zero _

variable [IsManifold 𝓘(ℝ,Space) ∞ M] [T2Space M]

namespace ExteriorPhase
variable (P : ExteriorPhase D χ u R₀)
include P

/-- The scalar factor without the cutoff is jointly smooth in the chart. -/
theorem scalar_joint (m : ℕ) : JointOn (region J χ) fun z : (ℝ × Space) × Sphere =>
    ((box D (atAngle u z.2) (base χ z.1) : ℝ) : ℂ) *
      (((opticalLapse D u (base χ z.1) z.2 - 1)^m : ℝ) : ℂ) := by
  have h1 := P.wave_joint.post Complex.ofRealCLM.contDiff
  have h2 := ((P.lapse_joint.sub (jointOn_base (contDiffOn_const (c := (1:ℝ))))).pow m).post
    Complex.ofRealCLM.contDiff
  exact h1.mul h2

theorem scalar_continuous (q : M → ℂ) (m : ℕ) (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) :
    Continuous (scalarSymbol D u q m p) := by
  have h := (P.scalar_joint m).at_point (coords_region hp hx)
  simp only [base_coords hx] at h
  have h1 : Continuous fun θ => q p.2 * (((box D (atAngle u θ) p : ℝ) : ℂ) *
      (((opticalLapse D u p θ - 1)^m : ℝ) : ℂ)) := continuous_const.mul h
  exact h1.congr fun θ => (mul_assoc _ _ _).symm

theorem symbol_continuous (q : M → ℂ) (m r : ℕ) (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) :
    Continuous (symbol D u q m r p) := by
  let L : ℝ × Space →L[ℝ] Space :=
    (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ p.2 : Space →L[ℝ] Space).comp (.snd ℝ ℝ Space)
  have h1 : Continuous fun θ => (conormal D χ u (coords χ p) θ).comp L :=
    (P.conormal_joint.at_point (coords_region hp hx)).clm_comp continuous_const
  have h2 (θ : Sphere) : D.metric p (opticalNormal D u p θ) =
      (conormal D χ u (coords χ p) θ).comp L :=
    ContinuousLinearMap.ext fun X => P.metric_normal hp hx θ X
  refine ((P.scalar_continuous q m hp hx).smul ((power_continuous r).comp h1)).congr fun θ => ?_
  rw [symbol,h2]
  rfl

/-- The integral converges absolutely at every point of the slab. -/
theorem converges (hq : ∀ x, q x ≠ 0 → x ∈ χ.source) (d : AnnulusDatum s₀ s₁ h) (m r : ℕ)
    (hp : p.1 ∈ J.carrier) :
    Integrable (integrand (fun θ => u (p.1,p.2,θ)) (symbol D u q m r p) h) := by
  by_cases hx : p.2 ∈ χ.source
  · have hc := P.symbol_continuous q m r hp hx
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    have hu := P.smooth.at_point (coords_region hp hx)
    have hu' : Measurable fun θ => u (p.1,p.2,θ) := by
      refine (hu.congr fun θ => ?_).measurable
      change u (p.1,χ.symm (χ p.2),θ) = _
      rw [χ.left_inv hx]
    exact integrand_integrable hu' hc.stronglyMeasurable d.borel d.integrable
      fun θ => hC θ (mem_univ _)
  · have h0 : q p.2 = 0 := not_not.mp fun h => hx (hq _ h)
    rw [symbol_zero h0]
    refine (integrable_zero Space ((ℝ × Space) [×r]→L[ℝ] ℂ) volume).congr
      (.of_forall fun ξ => ?_)
    rw [integrand]
    split_ifs
    · rfl
    · exact (smul_zero _).symm

/-- The components of the operator. -/
theorem operator_apply (hq : ∀ x, q x ≠ 0 → x ∈ χ.source) (d : AnnulusDatum s₀ s₁ h) (m r : ℕ)
    (hp : p.1 ∈ J.carrier) (v : Fin r → ℝ × Space) : operator D u q m r h p v =
      synthesis (fun θ => u (p.1,p.2,θ)) (fun θ => symbol D u q m r p θ v) h :=
  synthesis_map (P.converges hq d m r hp) (evaluate v)

variable [MeasurableSpace M] [BorelSpace M]

/-- The components along vectors with Borel coordinates are Borel functions. -/
theorem operator_pull (hq : ∀ x, q x ≠ 0 → x ∈ χ.source) (hc : Continuous q)
    (d : AnnulusDatum s₀ s₁ h) (m r : ℕ) {Y : Type*} [MeasurableSpace Y] {f : Y → ℝ × M}
    (hf : Measurable f) (hm : ∀ y, f y ∈ J.carrier ×ˢ χ.source) {X : Y → Fin r → ℝ × Space}
    (hX : ∀ k, Measurable fun y => mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ (f y).2 (X y k).2) :
    Measurable fun y => operator D u q m r h (f y) (X y) := by
  let g : Y → ↥(region J χ) := fun y => ⟨coords χ (f y),coords_region (hm y).1 (hm y).2⟩
  have hs : Measurable fun y => (⟨(f y).2,(hm y).2⟩ : ↥χ.source) :=
    (measurable_snd.comp hf).subtype_mk
  have hχ : Measurable fun y => χ (f y).2 :=
    (continuousOn_iff_continuous_restrict.mp χ.continuousOn).measurable.comp hs
  have hg : Measurable g := ((measurable_fst.comp hf).prodMk hχ).subtype_mk
  have hG : Measurable fun z : Y × Sphere => (g z.1,z.2) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  have hb (y : Y) : base χ (coords χ (f y)) = f y := base_coords (hm y).2
  have h1 : Measurable fun z : Y × Sphere => u ((f z.1).1,(f z.1).2,z.2) := by
    have he : (fun z : Y × Sphere => u ((f z.1).1,(f z.1).2,z.2)) =
        fun z => u ((f z.1).1,χ.symm (χ (f z.1).2),z.2) :=
      funext fun z => by rw [χ.left_inv (hm z.1).2]
    rw [he]
    exact P.smooth.borel.comp hG
  have h2 : Measurable fun z : Y × Sphere => scalarSymbol D u q m (f z.1) z.2 := by
    have h3 := (hc.measurable.comp (measurable_snd.comp (hf.comp measurable_fst))).mul
      ((P.scalar_joint m).borel.comp hG)
    have he : (fun z : Y × Sphere => scalarSymbol D u q m (f z.1) z.2) = fun z => q (f z.1).2 *
        (((box D (atAngle u z.2) (base χ (coords χ (f z.1))) : ℝ) : ℂ) *
          (((opticalLapse D u (base χ (coords χ (f z.1))) z.2 - 1)^m : ℝ) : ℂ)) :=
      funext fun z => by rw [hb,scalarSymbol,mul_assoc]
    rw [he]
    exact h3
  have h4 (k : Fin r) : Measurable fun z : Y × Sphere =>
      conormal D χ u (coords χ (f z.1)) z.2
        (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ (f z.1).2 (X z.1 k).2) := by
    have h5 := P.conormal_joint.borel.comp hG
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Space) (F := ℝ)).continuous.measurable.comp
      (h5.prodMk ((hX k).comp measurable_fst))
  have h6 : Measurable fun z : Y × Sphere => symbol D u q m r (f z.1) z.2 (X z.1) := by
    have h7 : Measurable fun z : Y × Sphere => scalarSymbol D u q m (f z.1) z.2 *
        ((∏ k, conormal D χ u (coords χ (f z.1)) z.2
          (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ (f z.1).2 (X z.1 k).2) : ℝ) : ℂ) :=
      h2.mul (Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ => h4 k))
    refine (congrArg Measurable (funext fun z => ?_)).mp h7
    change _ = scalarSymbol D u q m (f z.1) z.2 • power r _ (X z.1)
    rw [power_apply,smul_eq_mul]
    simp only [P.metric_normal (hm z.1).1 (hm z.1).2]
    rfl
  have h8 := (synthesis_borel (φ := fun y θ => u ((f y).1,(f y).2,θ))
    (a := fun y θ => symbol D u q m r (f y) θ (X y)) h1 h6.stronglyMeasurable d.borel).measurable
  exact (congrArg Measurable (funext fun y =>
    (P.operator_apply hq d m r (hm y).1 (X y)).symm)).mp h8

end ExteriorPhase

end Curvature.Optical.Lapse.FixedExterior
